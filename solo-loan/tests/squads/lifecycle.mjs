// Real Squads SDK and deployed ELF, exclusively on a disposable loopback validator.
import assert from "node:assert/strict";
import fs from "node:fs";
import crypto from "node:crypto";
import * as sq from "@sqds/multisig";
import {
  Connection,
  PublicKey,
  Keypair,
  Transaction,
  TransactionInstruction,
  TransactionMessage,
  ComputeBudgetProgram,
  SystemProgram,
} from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID,
  createInitializeMint2Instruction,
  getAssociatedTokenAddressSync,
  createAssociatedTokenAccountIdempotentInstruction,
  createMintToInstruction,
} from "@solana/spl-token";
const port = Number(process.argv[2]);
assert(Number.isInteger(port) && port >= 1024 && port <= 65000);
const c = new Connection(`http://127.0.0.1:${port}`, "confirmed");
const root = new URL("../../", import.meta.url);
const profile = process.env.LOAN_PROFILE ?? "local";
assert(["local", "devnet"].includes(profile));
const cfg = JSON.parse(fs.readFileSync(new URL("profiles/devnet.json", root)));
const repeated = (n) => new PublicKey(new Uint8Array(32).fill(n));
const program = repeated(77),
  mint = profile === "devnet" ? new PublicKey(cfg.mint) : repeated(11),
  revenue = profile === "devnet" ? new PublicKey(cfg.revenue) : repeated(12);
const payer = Keypair.generate(),
  a = Keypair.generate(),
  b = Keypair.generate(),
  executor = Keypair.generate();
const evidence = [];
let scenario = "setup";
let serial = 0;
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const hash = (x) => crypto.createHash("sha256").update(x).digest("hex");
const snapshot = async (keys) =>
  Promise.all(
    keys.map(async (k) => {
      const x = await c.getAccountInfo(k);
      return x
        ? {
            owner: x.owner.toBase58(),
            lamports: k.equals(payer.publicKey) ? 0 : x.lamports,
            data: x.data.toString("base64"),
            executable: x.executable,
            rentEpoch: x.rentEpoch,
          }
        : null;
    }),
  );
async function send(label, instructions, signers = [], expected = null, approval = null) {
  const writable = [
    ...new Map(
      instructions
        .flatMap((i) =>
          i.keys
            .filter((k) => k.isWritable)
            .map((k) => [k.pubkey.toBase58(), k.pubkey]),
        )
        .map((x) => x),
    ).values(),
  ];
  const before = expected === null ? null : await snapshot(writable);
  const block = await c.getLatestBlockhash();
  const tx = new Transaction({ feePayer: payer.publicKey, ...block }).add(
    ComputeBudgetProgram.setComputeUnitLimit({ units: 600000 + ++serial }),
    ...instructions,
  );
  tx.sign(
    ...[
      ...new Map(
        [payer, ...signers].map((k) => [k.publicKey.toBase58(), k]),
      ).values(),
    ],
  );
  const bytes = tx.serialize();
  assert(bytes.length <= 1232);
  const sig = await c.sendRawTransaction(bytes, { skipPreflight: true });
  const result = await c.confirmTransaction(
    { signature: sig, ...block },
    "confirmed",
  );
  let detail;
  for (let i = 0; i < 30; i++) {
    detail = await c.getTransaction(sig, {
      commitment: "confirmed",
      maxSupportedTransactionVersion: 0,
    });
    if (detail) break;
    await sleep(100);
  }
  assert(detail, "transaction metadata missing");
  assert.deepEqual(detail.meta.err, result.value.err);
  assert(detail.meta.computeUnitsConsumed > 0);
  if (expected === null)
    assert.equal(
      result.value.err,
      null,
      `${label}: ${JSON.stringify(result.value.err)}\n${detail.meta.logMessages.join("\n")}`,
    );
  else {
    assert.deepEqual(
      result.value.err,
      { InstructionError: [1, { Custom: expected }] },
      label,
    );
    assert.deepEqual(await snapshot(writable), before, `${label} rollback`);
  }
  let observedStatus;
  for (let i = 0; i < 30; i++) {
    observedStatus = (
      await c.getSignatureStatuses([sig], { searchTransactionHistory: true })
    ).value[0];
    if (
      observedStatus &&
      ["confirmed", "finalized"].includes(observedStatus.confirmationStatus)
    )
      break;
    await sleep(100);
  }
  assert(
    observedStatus &&
      ["confirmed", "finalized"].includes(observedStatus.confirmationStatus),
  );
  assert.deepEqual(observedStatus.err, result.value.err);
  assert.equal(observedStatus.slot, detail.slot);
  assert.equal(detail.transaction.signatures[0], sig);
  const transactionSigners = detail.transaction.message.accountKeys
    .slice(0, detail.transaction.message.header.numRequiredSignatures)
    .map(key => key.toBase58());
  if (approval) assert(transactionSigners.includes(approval.member));
  evidence.push({
    sequence: serial,
    scenario,
    approvalRole: approval?.role ?? null,
    approvalIndex: approval?.index ?? null,
    approvalVaultIndex: approval?.vaultIndex ?? null,
    approvalMember: approval?.member ?? null,
    approvalProposal: approval?.proposal ?? null,
    approvalMultisig: approval?.multisig ?? null,
    transactionSigners,
    label,
    signature: sig,
    status: observedStatus,
    slot: detail.slot,
    rollbackChecked: expected !== null,
    error: result.value.err,
    bytes: bytes.length,
    units: detail.meta.computeUnitsConsumed,
    loanCpi: detail.meta.logMessages.includes(`Program ${program} invoke [2]`),
  });
  console.log(
    `${label}: ${expected === null ? "PASS" : "expected rejection " + expected}`,
  );
  return detail;
}
async function drop(k) {
  const sig = await c.requestAirdrop(k, 2_000_000_000);
  await c.confirmTransaction(sig, "confirmed");
}
const ata = (k) => getAssociatedTokenAddressSync(mint, k, true);
async function value(k, spl) {
  return spl
    ? BigInt((await c.getTokenAccountBalance(ata(k))).value.amount)
    : BigInt(await c.getBalance(k));
}
async function tokens(k, amount = 100_000_000n) {
  await send("prepare token account", [
    createAssociatedTokenAccountIdempotentInstruction(
      payer.publicKey,
      ata(k),
      k,
      mint,
    ),
    ...(amount
      ? [createMintToInstruction(mint, ata(k), payer.publicKey, amount)]
      : []),
  ]);
}
const meta = (pubkey, isWritable = true, isSigner = false) => ({
  pubkey,
  isWritable,
  isSigner,
});
function instruction(d, op, q, index = 0) {
  const data = Buffer.alloc(op === 0 || op === 3 ? 85 : op === 4 ? 2 : 1);
  data[0] = op;
  if (op === 0 || op === 3) {
    data.writeBigUInt64LE(d.id, 1);
    data[9] = d.pt;
    data[10] = d.ct;
    [10_000_001n, 20_000_000n, 9_000_000n, d.deadline, 600n].forEach((v, i) =>
      data.writeBigUInt64LE(v, 11 + i * 8),
    );
    if (q) {
      data[83] = 1;
      data[84] = index;
    }
  }
  const keys = [meta(d.loan)],
    token = [meta(mint, false), meta(TOKEN_PROGRAM_ID, false)];
  if (op === 0) {
    keys.push(
      meta(d.borrower, true, true),
      meta(d.borrower, true, true),
      meta(SystemProgram.programId, false),
    );
    if (d.ct) keys.push(meta(ata(d.borrower)), meta(ata(d.loan)), ...token);
  }
  if (op === 3) {
    keys.push(
      meta(d.lender, true, true),
      meta(d.borrower),
      meta(revenue),
      meta(SystemProgram.programId, false),
    );
    if (d.pt)
      keys.push(
        meta(ata(d.lender)),
        meta(ata(d.borrower)),
        meta(ata(revenue)),
        ...token,
      );
  }
  if (op === 4) {
    keys.push(
      meta(d.borrower, true, true),
      meta(d.lender),
      meta(d.borrower),
      meta(SystemProgram.programId, false),
    );
    if (d.pt) keys.push(meta(ata(d.borrower)), meta(ata(d.lender)));
    if (d.ct) keys.push(meta(ata(d.loan)), meta(ata(d.borrower)));
    if (d.pt || d.ct) keys.push(...token);
  }
  if (q) keys.push(meta(q, false));
  return new TransactionInstruction({ programId: program, keys, data });
}
const account = async (k) => sq.accounts.Multisig.fromAccountAddress(c, k);
async function makeSquad(index, timeLock = 0) {
  const create = Keypair.generate(),
    [q] = sq.getMultisigPda({ createKey: create.publicKey });
  const [config] = sq.getProgramConfigPda({});
  const global = await sq.accounts.ProgramConfig.fromAccountAddress(c, config);
  await send(
    "create real 2-of-3 multisig",
    [
      sq.instructions.multisigCreateV2({
        treasury: global.treasury,
        creator: payer.publicKey,
        multisigPda: q,
        configAuthority: null,
        threshold: 2,
        members: [
          { key: a.publicKey, permissions: sq.types.Permissions.all() },
          {
            key: b.publicKey,
            permissions: sq.types.Permissions.fromPermissions([
              sq.types.Permission.Vote,
            ]),
          },
          {
            key: executor.publicKey,
            permissions: sq.types.Permissions.fromPermissions([
              sq.types.Permission.Execute,
            ]),
          },
        ],
        timeLock,
        createKey: create.publicKey,
        rentCollector: index === 0 ? null : payer.publicKey,
      }),
    ],
    [create],
  );
  const [vault] = sq.getVaultPda({ multisigPda: q, index });
  await drop(vault);
  await tokens(vault);
  assert.equal((await account(q)).threshold, 2);
  return { q, vault, index };
}
async function propose(s, ixs) {
  const n = BigInt((await account(s.q)).transactionIndex.toString()) + 1n;
  const common = {
    multisigPda: s.q,
    transactionIndex: n,
    creator: a.publicKey,
    rentPayer: payer.publicKey,
  };
  await send(
    "store vault transaction",
    [
      sq.instructions.vaultTransactionCreate({
        ...common,
        vaultIndex: s.index,
        ephemeralSigners: 0,
        transactionMessage: new TransactionMessage({
          payerKey: s.vault,
          recentBlockhash: (await c.getLatestBlockhash()).blockhash,
          instructions: ixs,
        }),
      }),
    ],
    [a],
  );
  await send(
    "create proposal",
    [sq.instructions.proposalCreate({ ...common, isDraft: false })],
    [a],
  );
  return n;
}
async function approve(s, n, member) {
  await send(
    "approve proposal",
    [
      sq.instructions.proposalApprove({
        multisigPda: s.q,
        transactionIndex: n,
        member: member.publicKey,
      }),
    ],
    [member],
    null,
    {
      role: member.publicKey.equals(a.publicKey) ? "all-permissions" : "vote-only",
      member: member.publicKey.toBase58(), index: n.toString(), vaultIndex: s.index,
      multisig: s.q.toBase58(),
      proposal: sq.getProposalPda({ multisigPda: s.q, transactionIndex: n })[0].toBase58(),
    },
  );
}
async function execute(s, n, label, expected = null, member = executor) {
  const { instruction: ix } = await sq.instructions.vaultTransactionExecute({
    connection: c,
    multisigPda: s.q,
    transactionIndex: n,
    member: member.publicKey,
  });
  return send(label, [ix], [member], expected);
}
async function via(s, ix, label, negative = false) {
  const n = await propose(s, [ix]);
  if (negative)
    await execute(
      s,
      n,
      "unapproved proposal",
      new sq.generated.InvalidProposalStatusError().code,
    );
  await approve(s, n, a);
  if (negative)
    await execute(
      s,
      n,
      "one vote is insufficient",
      new sq.generated.InvalidProposalStatusError().code,
    );
  await approve(s, n, b);
  if (negative) {
    await execute(
      s,
      n,
      "vote-only member cannot execute",
      new sq.generated.UnauthorizedError().code,
      b,
    );
    await execute(
      s,
      n,
      "nonmember cannot execute",
      new sq.generated.NotAMemberError().code,
      payer,
    );
  }
  const result = await execute(s, n, label);
  assert(result.meta.logMessages.includes(`Program ${program} invoke [2]`));
  const [proposal] = sq.getProposalPda({
    multisigPda: s.q,
    transactionIndex: n,
  });
  assert.equal(
    (await sq.accounts.Proposal.fromAccountAddress(c, proposal)).status.__kind,
    "Executed",
  );
  if (negative)
    await execute(
      s,
      n,
      "executed proposal cannot replay",
      new sq.generated.InvalidProposalStatusError().code,
    );
}
await drop(payer.publicKey);
await drop(a.publicKey);
await drop(b.publicKey);
await drop(executor.publicKey);
await drop(revenue);
async function executable(key, file) {
  let x = await c.getAccountInfo(key);
  assert(x?.executable);
  if (x.owner.toBase58() === "BPFLoaderUpgradeab1e11111111111111111111111") {
    assert.equal(x.data.readUInt32LE(0), 2);
    x = await c.getAccountInfo(new PublicKey(x.data.subarray(4, 36)));
    assert.equal(x.data.readUInt32LE(0), 3);
    x = { ...x, data: x.data.subarray(45) };
  } else
    assert.equal(
      x.owner.toBase58(),
      "BPFLoader2111111111111111111111111111111111",
    );
  const expected = fs.readFileSync(new URL(file, root));
  assert.deepEqual(x.data, expected);
  return hash(expected);
}
const pin = JSON.parse(
  fs.readFileSync(new URL("fixtures/squads-devnet.json", root)),
);
assert.equal(
  await executable(sq.PROGRAM_ID, "artifacts/squads/squads-v4.so"),
  pin.elfSha256,
);
assert.equal(
  hash((await c.getAccountInfo(new PublicKey(pin.config))).data),
  pin.configSha256,
);
await executable(
  TOKEN_PROGRAM_ID,
  "artifacts/token-fixtures/spl_token-3.5.0.so",
);
await executable(
  new PublicKey("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"),
  "artifacts/token-fixtures/spl_associated_token_account-1.1.1.so",
);
const elf = fs.readFileSync(
  new URL("program/target/deploy/solo_loan.so", root),
);
assert.deepEqual((await c.getAccountInfo(program)).data, elf);
await send("initialize local USDC fixture", [
  createInitializeMint2Instruction(mint, 6, payer.publicKey, null),
]);
await tokens(revenue, 0n);
const squads = [await makeSquad(0), await makeSquad(7)];
let id = 1n;
const completed = [];
const custodyReceiptsChecked = [];
const liveRent = BigInt(await c.getMinimumBalanceForRentExemption(224));
const receiptRent = BigInt(await c.getMinimumBalanceForRentExemption(144));
assert(liveRent >= receiptRent);
const pendingRefund = liveRent - receiptRent;
async function checkTokenCustody(loan, amount, lamports) {
  const info = await c.getAccountInfo(ata(loan));
  assert(info && info.owner.equals(TOKEN_PROGRAM_ID) && !info.executable);
  const bytes = info.data;
  assert.equal(bytes.length, 165);
  assert(bytes.subarray(0, 32).equals(mint.toBuffer()));
  assert(bytes.subarray(32, 64).equals(loan.toBuffer()));
  assert.equal(bytes.readBigUInt64LE(64), amount);
  assert.equal(bytes.readUInt32LE(72), 0);
  assert.equal(bytes[108], 1);
  assert.equal(bytes.readUInt32LE(109), 0);
  assert.equal(bytes.readBigUInt64LE(121), 0n);
  assert.equal(bytes.readUInt32LE(129), 0);
  assert.equal(info.lamports, lamports);
}
for (const role of ["borrower", "lender"])
  for (const pt of [0, 1])
    for (const ct of [0, 1]) {
      scenario = `${role} principal=${pt} collateral=${ct}`;
      const s = squads[ct],
        wallet = Keypair.generate();
      await drop(wallet.publicKey);
      await tokens(wallet.publicKey);
      const borrower = role === "borrower" ? s.vault : wallet.publicKey,
        lender = role === "lender" ? s.vault : wallet.publicKey;
      const seed = Buffer.alloc(8);
      seed.writeBigUInt64LE(id);
      const [loan, bump] = PublicKey.findProgramAddressSync(
        [Buffer.from("solo-loan"), borrower.toBuffer(), seed],
        program,
      );
      const slot = await c.getSlot(),
        time = await c.getBlockTime(slot);
      assert(time);
      const d = {
        borrower,
        lender,
        loan,
        id: id++,
        pt,
        ct,
        deadline: BigInt(time + 600),
      };
      if (ct) await tokens(loan, 0n);
      const label = `${role} principal=${pt} collateral=${ct}`;
      assert.equal(await c.getAccountInfo(loan), null);
      const borrowerSolBefore = await value(borrower, false);
      const borrowerCollateralBefore = await value(borrower, ct);
      const custodyLamports = ct
        ? (await c.getAccountInfo(ata(loan))).lamports
        : 0;
      if (ct) await checkTokenCustody(loan, 0n, custodyLamports);
      if (role === "borrower")
        await via(
          s,
          instruction(d, 0, s.q, s.index),
          label + " create",
          d.id === 1n,
        );
      else await send(label + " create", [instruction(d, 0)], [wallet]);
      const opened = await c.getAccountInfo(loan);
      assert(opened.owner.equals(program) && !opened.executable);
      assert.equal(opened.data.length, 224);
      assert.equal(opened.data.subarray(0, 8).toString(), "SOLOLOAN");
      assert.equal(opened.data[8], bump);
      assert.equal(opened.data[9], 0);
      assert.equal(opened.data.readBigUInt64LE(144), liveRent);
      assert(opened.data.subarray(192, 224).equals(borrower.toBuffer()));
      assert.equal(BigInt(opened.lamports), liveRent + (ct ? 0n : 20_000_000n));
      assert.equal(
        (await value(borrower, false)) - borrowerSolBefore,
        -liveRent - (ct ? 0n : 20_000_000n),
      );
      assert.equal(
        (await value(borrower, ct)) - borrowerCollateralBefore,
        -20_000_000n - (ct ? 0n : liveRent),
      );
      if (ct) await checkTokenCustody(loan, 20_000_000n, custodyLamports);
      const beforeFund = await Promise.all([
        value(borrower, pt),
        value(lender, pt),
        value(revenue, pt),
      ]);
      if (role === "lender")
        await via(s, instruction(d, 3, s.q, s.index), label + " fund");
      else await send(label + " fund", [instruction(d, 3)], [wallet]);
      const funded = await c.getAccountInfo(loan);
      assert(funded.owner.equals(program) && !funded.executable);
      assert.equal(funded.lamports, opened.lamports);
      const activation = funded.data.readBigInt64LE(128);
      const maturity = funded.data.readBigInt64LE(136);
      assert(activation > 0n && activation < d.deadline);
      assert.equal(maturity, activation + 600n);
      const expectedActive = Buffer.from(opened.data);
      expectedActive[9] = 1;
      lender.toBuffer().copy(expectedActive, 48);
      expectedActive.writeBigInt64LE(activation, 128);
      expectedActive.writeBigInt64LE(maturity, 136);
      assert.deepEqual(funded.data, expectedActive);
      if (ct) await checkTokenCustody(loan, 20_000_000n, custodyLamports);
      const afterFund = await Promise.all([
        value(borrower, pt),
        value(lender, pt),
        value(revenue, pt),
      ]);
      assert.deepEqual(
        afterFund.map((v, i) => v - beforeFund[i]),
        [10_000_001n, -10_100_002n, 100_001n],
      );
      const beforeRepay = await Promise.all([
        value(borrower, pt),
        value(lender, pt),
        value(borrower, ct),
      ]);
      if (role === "borrower")
        await via(s, instruction(d, 4), label + " repay");
      else await send(label + " repay", [instruction(d, 4)], [wallet]);
      assert.equal((await c.getAccountInfo(loan)).data[9], 4);
      const afterRepay = await Promise.all([
        value(borrower, pt),
        value(lender, pt),
        value(borrower, ct),
      ]);
      assert.equal(afterRepay[1] - beforeRepay[1], 9_000_000n);
      assert.equal(
        afterRepay[0] - beforeRepay[0],
        -9_000_000n + (pt === ct ? 20_000_000n : 0n),
      );
      assert.equal(
        afterRepay[2] - beforeRepay[2],
        20_000_000n - (pt === ct ? 9_000_000n : 0n),
      );
      completed.push(label);
      const terminal = await c.getAccountInfo(loan);
      assert(terminal.owner.equals(program) && !terminal.executable);
      const state = terminal.data;
      assert.equal(state.length, 144);
      const timestamp = state.readBigInt64LE(88);
      assert(timestamp >= activation && timestamp < maturity);
      const expectedReceipt = Buffer.alloc(144);
      expectedReceipt.write("SOLOEND1");
      expectedReceipt[8] = bump;
      expectedReceipt[9] = 4;
      expectedReceipt[10] = pt;
      expectedReceipt[11] = ct;
      borrower.toBuffer().copy(expectedReceipt, 16);
      lender.toBuffer().copy(expectedReceipt, 48);
      expectedReceipt.writeBigUInt64LE(d.id, 80);
      expectedReceipt.writeBigInt64LE(timestamp, 88);
      borrower.toBuffer().copy(expectedReceipt, 96);
      expectedReceipt.writeBigUInt64LE(pendingRefund, 128);
      // Ordinary repayment leaves no pending USDC; reserved bytes remain zero.
      assert.deepEqual(state, expectedReceipt);
      assert.equal(BigInt(terminal.lamports), receiptRent + pendingRefund);
      if (ct) await checkTokenCustody(loan, 0n, custodyLamports);
      custodyReceiptsChecked.push(label);
    }
// Timelocked governance uses actual on-chain time and retries the same proposal.
scenario = "timelock";
const delayed = await makeSquad(3, 10),
  wallet = Keypair.generate();
await drop(wallet.publicKey);
const seed = Buffer.alloc(8);
seed.writeBigUInt64LE(99n);
const [loan] = PublicKey.findProgramAddressSync(
  [Buffer.from("solo-loan"), delayed.vault.toBuffer(), seed],
  program,
);
const d = {
  borrower: delayed.vault,
  lender: wallet.publicKey,
  loan,
  id: 99n,
  pt: 0,
  ct: 0,
  deadline: BigInt((await c.getBlockTime(await c.getSlot())) + 600),
};
const n = await propose(delayed, [instruction(d, 0, delayed.q, delayed.index)]);
await approve(delayed, n, a);
await approve(delayed, n, b);
await execute(
  delayed,
  n,
  "timelock not elapsed",
  new sq.generated.TimeLockNotReleasedError().code,
);
const [proposal] = sq.getProposalPda({
  multisigPda: delayed.q,
  transactionIndex: n,
});
const approved = Number(
  (await sq.accounts.Proposal.fromAccountAddress(c, proposal)).status.timestamp,
);
let ready = false;
for (let i = 0; i < 60; i++) {
  if ((await c.getBlockTime(await c.getSlot())) >= approved + 10) {
    ready = true;
    break;
  }
  await sleep(500);
}
assert(ready, "timelock timeout");
await execute(delayed, n, "timelock elapsed create");
assert.equal((await c.getAccountInfo(loan)).data[9], 0);
assert.deepEqual(
  completed,
  ["borrower", "lender"].flatMap((role) =>
    [0, 1].flatMap((pt) =>
      [0, 1].map((ct) => `${role} principal=${pt} collateral=${ct}`),
    ),
  ),
);
assert.equal(new Set(evidence.map((x) => x.signature)).size, evidence.length);
const report = {
  profile,
  programSha256: hash(elf),
  squadsPin: JSON.parse(
    fs.readFileSync(new URL("fixtures/squads-devnet.json", root)),
  ),
  scenarios: completed.length,
  completed,
  custodyReceiptsChecked,
  transactions: evidence.length,
  success: evidence.filter((x) => !x.error).length,
  rejections: evidence.filter((x) => x.error).length,
  evidence,
};
fs.writeFileSync(
  new URL("artifacts/squads-results.json", root),
  JSON.stringify(report, null, 2) + "\n",
);
console.log(
  `SQUADS PASS scenarios=8 transactions=${report.transactions} rejections=${report.rejections}`,
);
