// Solo Loan used by the real Squads multisig program (2 of 3) on a real validator on this computer.
// Started by `run-validator.sh squads`. As in local_validator.rs, every transaction is read back and the
// list of all balances it changed, the network fee included, must be exactly the expected one.
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
// @sqds/multisig and @solana/web3.js come from the folder in SQUADS_MODULES.
const need = createRequire(process.env.SQUADS_MODULES + "/");
const sq = need("@sqds/multisig");
const { Connection, PublicKey, Keypair, Transaction, TransactionInstruction, TransactionMessage,
  ComputeBudgetProgram, SystemProgram } = need("@solana/web3.js");

const [port, issuerFile] = process.argv.slice(2);
const c = new Connection(`http://127.0.0.1:${port}`, "confirmed");
const issuer = Keypair.fromSecretKey(new Uint8Array(JSON.parse(fs.readFileSync(issuerFile))));
const key = (x) => new PublicKey(x);
const PROGRAM = new PublicKey(Buffer.from("0123456789abcdefghijklmnopqrstuv"));
const SYSTEM = SystemProgram.programId;
const TOKEN = key("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ATA = key("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const MINT = key(process.env.LOAN_TREASURY ? "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v" : "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
const TREASURY = key(process.env.LOAN_TREASURY || "7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5");
const [BORROWER, LENDER, SOL, USDC] = [0, 1, 0, 1];
const [REPAID, DEFAULT, CANCEL] = [3, 4, 5];
const FEE = 5000n, WEALTH = 60_000_000_000n;
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const until = async (what, test, limit = 60_000) => {
  for (const start = Date.now(); Date.now() - start < limit; await sleep(120)) {
    const x = await test();
    if (x) return x;
  }
  assert.fail(`waited too long: ${what}`);
};

// ---------------------------------------------------------------- instructions
const u64 = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(x)); return b; };
const u32 = (x) => { const b = Buffer.alloc(4); b.writeUInt32LE(x); return b; };
const m = (pubkey, isWritable = false, isSigner = false) => ({ pubkey, isWritable, isSigner });
const w = (k) => m(k, true), s = (k) => m(k, true, true), sr = (k) => m(k, false, true);
const ix = (programId, keys, ...data) => new TransactionInstruction({ programId, keys, data: Buffer.concat(data.map((x) => Buffer.from(x))) });
const at = (k) => PublicKey.findProgramAddressSync([k.toBuffer(), TOKEN.toBuffer(), MINT.toBuffer()], ATA)[0];
const prepare = (payer, k) => ix(ATA, [s(payer), w(at(k)), m(k), m(MINT), m(SYSTEM), m(TOKEN)], [1]);

class Deal {
  constructor(maker, taker, side, kind, id, t) {
    Object.assign(this, { maker, taker, side, kind, id, t, p: 1_000_000_001n, c: 2_000_000_003n, r: 1_100_000_007n });
    this.l = PublicKey.findProgramAddressSync([Buffer.from("loan"), maker.toBuffer(), u64(id)], PROGRAM)[0];
    this.borrower = side === BORROWER ? maker : taker;
    this.lender = side === LENDER ? maker : taker;
    this.fee = (this.p + 99n) / 100n;
    this.terms = Buffer.concat([Buffer.from([side, kind]), u64(this.p), u64(this.c), u64(this.r), u32(t)]);
  }
  to(k, coin) { return w(coin === SOL ? k : at(k)); }
  receiver(end, coin) {
    if (end === CANCEL) return this.maker;
    return (end === REPAID) === (coin === this.kind) ? this.lender : this.borrower;
  }
  owed(end, coin) {
    const principal = coin === this.kind;
    if (end === CANCEL) return principal ? (this.side === LENDER ? this.p + this.fee : 0n) : this.side === BORROWER ? this.c : 0n;
    return principal ? (end === REPAID ? this.r : 0n) : this.c;
  }
  calls(what, by, end) {
    const { l } = this, u = at(l), tail = [m(SYSTEM), m(TOKEN)];
    switch (what) {
      case "create": return [prepare(by, l), ix(PROGRAM, [s(this.maker), w(l), w(u), w(at(this.maker)), ...tail], [0], u64(this.id), this.terms)];
      case "cancel": return [ix(PROGRAM, [sr(this.maker), w(l)], [1])];
      case "accept": return [ix(PROGRAM, [s(this.taker), w(l), w(u), w(at(this.taker)), this.to(this.borrower, this.kind), this.to(TREASURY, this.kind), ...tail], [2], this.terms)];
      case "repay": return [ix(PROGRAM, [s(by), w(l), w(u), w(at(by)), ...tail], [3], this.terms, this.borrower.toBuffer())];
      case "claim": return [ix(PROGRAM, [sr(this.lender), w(l)], [4])];
      case "usdc": return [ix(PROGRAM, [w(l), w(at(this.receiver(end, USDC))), w(u), m(TOKEN)], [5, 1])];
      case "sol": return [ix(PROGRAM, [w(l), w(this.receiver(end, SOL))], [5, 0])];
      case "refund": return [ix(PROGRAM, [w(l), w(this.maker)], [6])];
    }
    assert.fail(what);
  }
  // What a step must move, by the tables of the design, without the network fee.
  expect(moves, what, by, end) {
    const { l } = this, coll = 1 - this.kind;
    const stake = (side, k) => side === BORROWER ? flow(moves, coll, k, l, this.c) : flow(moves, this.kind, k, l, this.p + this.fee);
    if (what === "create") {
      flow(moves, SOL, by, at(l), ru);
      flow(moves, SOL, by, l, rl);
      stake(this.side, this.maker);
    } else if (what === "accept") {
      stake(1 - this.side, this.taker);
      flow(moves, this.kind, l, this.borrower, this.p);
      flow(moves, this.kind, l, TREASURY, this.fee);
    } else if (what === "repay") flow(moves, this.kind, by, l, this.r);
    else if (what === "sol") flow(moves, SOL, l, this.receiver(end, SOL), this.owed(end, SOL));
    else if (what === "usdc") {
      flow(moves, USDC, l, this.receiver(end, USDC), this.owed(end, USDC));
      flow(moves, SOL, at(l), l, ru);
    } else if (what === "refund") flow(moves, SOL, l, this.maker, ru);
    return moves;
  }
}

// ---------------------------------------------------------------- transactions
// Changes by "address coin".
function moved(moves, k, coin, x) {
  const name = `${k} ${coin}`, v = (moves[name] ?? 0n) + x;
  if (v === 0n) delete moves[name];
  else moves[name] = v;
}
function flow(moves, coin, from, to, x) {
  const a = (k) => (coin === SOL ? k : at(k));
  moved(moves, a(from), coin, -x);
  moved(moves, a(to), coin, x);
}
const fee = (k, n = 1n) => { const v = {}; moved(v, k, SOL, -FEE * n); return v; };
let serial = 0, sent = 0, refused = 0;

/// The first signer pays the network fee. Refusals are sent without preflight, so that they reach a block.
async function send(signers, list, preflight = true) {
  const { blockhash } = await c.getLatestBlockhash("confirmed");
  const tx = new Transaction({ feePayer: signers[0].publicKey, recentBlockhash: blockhash });
  tx.add(ComputeBudgetProgram.setComputeUnitLimit({ units: 600_000 - ++serial }), ...list);
  tx.sign(...signers);
  const sig = await c.sendRawTransaction(tx.serialize(), { skipPreflight: !preflight, preflightCommitment: "confirmed" });
  const t = await until(sig, () => c.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }));
  sent++;
  const keys = t.transaction.message.staticAccountKeys ?? t.transaction.message.accountKeys;
  const moves = {};
  for (const [sol, usdc, sign] of [["preBalances", "preTokenBalances", -1n], ["postBalances", "postTokenBalances", 1n]]) {
    assert.equal(t.meta[sol].length, keys.length);
    t.meta[sol].forEach((x, i) => moved(moves, keys[i], SOL, sign * BigInt(x)));
    t.meta[usdc].forEach((x) => moved(moves, keys[x.accountIndex], USDC, sign * BigInt(x.uiTokenAmount.amount)));
  }
  return { err: t.meta.err, moves, time: t.blockTime, logs: t.meta.logMessages };
}
async function ok(signers, list) {
  const r = await send(signers, list);
  assert.equal(r.err, null, JSON.stringify(r.err) + "\n" + r.logs.join("\n"));
  return r;
}
async function no(why, signers, list) {
  const r = await send(signers, list, false);
  assert.deepEqual(r.err, { InstructionError: [1, { Custom: why }] }, r.logs.join("\n"));
  assert.deepEqual(r.moves, fee(signers[0].publicKey, BigInt(signers.length)), "a refusal costs more than the fee");
  refused++;
  return r;
}
/// A step by an ordinary wallet.
async function step(d, what, who, end) {
  const by = who.publicKey;
  const r = await ok([who], what.flatMap((x) => d.calls(x, by, end)));
  assert.deepEqual(r.moves, what.reduce((v, x) => d.expect(v, x, by, end), fee(by)), what.join());
  return r;
}
/// A stranger sends the payouts; afterwards the loan holds nothing but its receipt.
async function finish(d, who, end) {
  await step(d, ["usdc", "sol", "refund"], who, end);
  await empty(d, end);
}
async function empty(d, end) {
  const a = await c.getAccountInfo(d.l);
  assert.deepEqual([a.data.length, a.data[0], a.data.readBigUInt64LE(120), a.data[128], BigInt(a.lamports)], [129, end, 0n, 1, rl]);
  assert.equal(await c.getAccountInfo(at(d.l)), null);
}
const phase = async (d) => (await c.getAccountInfo(d.l))?.data[0] ?? 0;
const clock = async () => Number((await c.getAccountInfo(key("SysvarC1ock11111111111111111111111111111111"))).data.readBigInt64LE(32));

async function people(keys) {
  const i = issuer.publicKey;
  await ok([issuer], keys.flatMap((k) => [
    SystemProgram.transfer({ fromPubkey: i, toPubkey: k, lamports: WEALTH }),
    prepare(i, k),
    ix(TOKEN, [w(MINT), w(at(k)), sr(i)], [7], u64(WEALTH)),
  ]));
}
const wallets = async (n) => {
  const v = Array.from({ length: n }, () => Keypair.generate());
  await people(v.map((x) => x.publicKey));
  return v;
};

// ---------------------------------------------------------------- the multisig
const P = sq.types.Permission, code = (E) => new E().code;
const NOT_APPROVED = code(sq.generated.InvalidProposalStatusError);
const LOCKED = code(sq.generated.TimeLockNotReleasedError);

/// A 2-of-3 multisig: one member may do everything, one only votes, one only executes.
class Squad {
  static async open(index = 0, timeLock = 0) {
    const x = new Squad();
    const create = Keypair.generate();
    [x.admin, x.voter, x.executor] = await wallets(3);
    x.q = sq.getMultisigPda({ createKey: create.publicKey })[0];
    x.vault = sq.getVaultPda({ multisigPda: x.q, index })[0];
    x.index = index;
    x.n = 0n;
    const config = await sq.accounts.ProgramConfig.fromAccountAddress(c, sq.getProgramConfigPda({})[0]);
    const may = (k, ...list) => ({ key: k.publicKey, permissions: sq.types.Permissions.fromPermissions(list) });
    await ok([issuer, create], [sq.instructions.multisigCreateV2({
      treasury: config.treasury, creator: issuer.publicKey, multisigPda: x.q, configAuthority: null, threshold: 2, timeLock,
      members: [may(x.admin, P.Initiate, P.Vote, P.Execute), may(x.voter, P.Vote), may(x.executor, P.Execute)],
      createKey: create.publicKey, rentCollector: null,
    })]);
    await people([x.vault]);
    return x;
  }
  async propose(list, votes = 2) {
    const transactionIndex = ++this.n, base = { multisigPda: this.q, transactionIndex };
    const by = { ...base, creator: this.admin.publicKey, rentPayer: this.admin.publicKey };
    const { blockhash } = await c.getLatestBlockhash("confirmed");
    const transactionMessage = new TransactionMessage({ payerKey: this.vault, recentBlockhash: blockhash, instructions: list });
    await ok([this.admin], [
      sq.instructions.vaultTransactionCreate({ ...by, vaultIndex: this.index, ephemeralSigners: 0, transactionMessage }),
      sq.instructions.proposalCreate({ ...by, isDraft: false }),
    ]);
    if (votes) await this.vote(transactionIndex, votes);
    return transactionIndex;
  }
  async vote(transactionIndex, votes) {
    const all = [this.admin, this.voter].slice(0, votes);
    await ok(all, all.map((x) => sq.instructions.proposalApprove({ multisigPda: this.q, transactionIndex, member: x.publicKey })));
  }
  async status(transactionIndex) {
    const [k] = sq.getProposalPda({ multisigPda: this.q, transactionIndex });
    return (await sq.accounts.Proposal.fromAccountAddress(c, k)).status;
  }
  async execution(transactionIndex) {
    const { instruction } = await sq.instructions.vaultTransactionExecute({ connection: c, multisigPda: this.q, transactionIndex, member: this.executor.publicKey });
    return instruction;
  }
  async execute(n, d, what, end) {
    const r = await ok([this.executor], [await this.execution(n)]);
    assert(r.logs.includes(`Program ${PROGRAM} invoke [2]`), "not called by the multisig");
    assert.deepEqual(r.moves, what.reduce((v, x) => d.expect(v, x, this.vault, end), fee(this.executor.publicKey)), what.join());
    assert.equal((await this.status(n)).__kind, "Executed");
    await no(NOT_APPROVED, [this.executor], [await this.execution(n)]); // never twice
    return r;
  }
  async refuse(n, why) {
    await no(why, [this.executor], [await this.execution(n)]);
  }
  /// Proposal, votes and execution of a step.
  async step(d, what, end) {
    return this.execute(await this.propose(d.calls(what, this.vault, end)), d, [what], end);
  }
}
// The rent falls soon after the start (see run-validator.sh); the scenes use the lower one.
const old = await c.getMinimumBalanceForRentExemption(129);
await until("the rent does not fall", async () => (await c.getMinimumBalanceForRentExemption(129)) < old, 120_000);
const [rl, ru] = (await Promise.all([129, 165].map((x) => c.getMinimumBalanceForRentExemption(x)))).map(BigInt);

// ---------------------------------------------------------------- scenes

/// The vault is maker or taker, borrower or lender, in both kinds. As borrower it repays, as lender it
/// claims the collateral, each by a proposal. Strangers send the payouts.
async function every_role(maker) {
  const q = await Squad.open(maker ? 0 : 3), [other, stranger] = await wallets(2);
  let n = 0;
  for (const side of [BORROWER, LENDER])
    for (const kind of [SOL, USDC]) {
      const [a, b] = maker ? [q.vault, other.publicKey] : [other.publicKey, q.vault];
      const d = new Deal(a, b, side, kind, ++n, 0);
      if (maker) await q.step(d, "create");
      else await step(d, ["create"], other);
      if (maker) await step(d, ["accept"], other);
      else await q.step(d, "accept");
      assert.equal(await phase(d), 2);
      const borrows = d.borrower.equals(q.vault), end = borrows ? REPAID : DEFAULT;
      await q.step(d, borrows ? "repay" : "claim", end);
      await finish(d, stranger, end);
    }
  assert.equal(n, 4);
  return `${n} loans, each step of the vault an approved proposal`;
}
/// The vault withdraws offers of every shape, replaces one in a single proposal, and pays itself out.
async function cancelled_and_replaced() {
  const q = await Squad.open(1), [other, stranger] = await wallets(2);
  let n = 0;
  for (const side of [BORROWER, LENDER])
    for (const kind of [SOL, USDC]) {
      const d = new Deal(q.vault, other.publicKey, side, kind, ++n, 0);
      await q.step(d, "create");
      await q.step(d, "cancel", CANCEL);
      await finish(d, stranger, CANCEL);
    }
  const old = new Deal(q.vault, other.publicKey, BORROWER, SOL, 10, 0), next = new Deal(q.vault, other.publicKey, LENDER, SOL, 11, 0);
  await q.step(old, "create");
  const p = await q.propose([...old.calls("cancel"), ...next.calls("create", q.vault)]);
  await q.execute(p, next, ["create"]);
  assert.deepEqual([await phase(old), await phase(next)], [CANCEL, 1]);
  await q.step(next, "cancel", CANCEL);
  for (const d of [old, next]) {
    const steps = ["usdc", "sol", "refund"];
    await q.execute(await q.propose(steps.flatMap((x) => d.calls(x, q.vault, CANCEL))), d, steps, CANCEL);
    await empty(d, CANCEL);
  }
  return `${n + 2} offers, everything came back`;
}
/// The vault repays loans of two other people, in each coin.
async function pays_for_others() {
  const q = await Squad.open(), [maker, taker, stranger] = await wallets(3);
  for (const kind of [SOL, USDC]) {
    const d = new Deal(maker.publicKey, taker.publicKey, LENDER, kind, kind, 3600);
    await step(d, ["create"], maker);
    await step(d, ["accept"], taker);
    await q.step(d, "repay", REPAID);
    await finish(d, stranger, REPAID);
  }
  return "2 loans of others repaid";
}
/// Proposals approved early and executed late, with a time lock of six seconds.
async function early_and_late() {
  const q = await Squad.open(2, 6), [other, stranger] = await wallets(2);
  const loan = async (side, id, t) => {
    const d = new Deal(other.publicKey, q.vault, side, USDC, id, t);
    await step(d, ["create"], other);
    const n = await q.propose(d.calls("accept", q.vault));
    await q.refuse(n, LOCKED);
    await free(n);
    const r = await q.execute(n, d, ["accept"]);
    return [d, r.time + t];
  };
  const free = async (n) => {
    const t = Number((await q.status(n)).timestamp) + 6;
    await until("time lock", async () => (await clock()) > t);
  };
  const deadline = (t) => until("deadline", async () => (await clock()) >= t);
  // The claim is approved long before the deadline. Too early it fails, and stays approved.
  let [d, t] = await loan(BORROWER, 1, 25);
  let n = await q.propose(d.calls("claim"));
  await free(n);
  const r = await no(107, [q.executor], [await q.execution(n)]);
  assert(r.time < t);
  assert.equal((await q.status(n)).__kind, "Approved");
  await deadline(t);
  await q.execute(n, d, ["claim"], DEFAULT);
  await finish(d, stranger, DEFAULT);
  // The repayment is approved in time and executed after the deadline, before the lender claims.
  [d, t] = await loan(LENDER, 2, 3);
  n = await q.propose(d.calls("repay", q.vault));
  await free(n);
  await deadline(t);
  assert((await q.execute(n, d, ["repay"], REPAID)).time >= t);
  await finish(d, stranger, REPAID);
  // Here the lender was faster: the vault does not pay, and keeps what it has borrowed.
  [d, t] = await loan(LENDER, 3, 0);
  n = await q.propose(d.calls("repay", q.vault));
  await step(d, ["claim"], other, DEFAULT);
  await free(n);
  await q.refuse(n, 105);
  await finish(d, stranger, DEFAULT);
  return "a claim too early and then in time, a repayment after the deadline, a repayment too late";
}
/// While the members vote, the offer is cancelled or taken. Nothing is paid. Also votes that are missing.
async function changed_meanwhile() {
  const q = await Squad.open(), thieves = await Squad.open(), [other, third, stranger] = await wallets(3);
  let n = 0;
  for (const kind of [SOL, USDC]) {
    // The offer of somebody else is cancelled.
    let d = new Deal(other.publicKey, q.vault, BORROWER, kind, ++n, 0);
    await step(d, ["create"], other);
    let p = await q.propose(d.calls("accept", q.vault), 0);
    await q.refuse(p, NOT_APPROVED);
    await step(d, ["cancel"], other, CANCEL);
    await q.vote(p, 2);
    await q.refuse(p, 105);
    await finish(d, stranger, CANCEL);
    // It is taken by a third person.
    d = new Deal(other.publicKey, third.publicKey, BORROWER, kind, ++n, 0);
    await step(d, ["create"], other);
    p = await q.propose(new Deal(other.publicKey, q.vault, BORROWER, kind, n, 0).calls("accept", q.vault));
    await step(d, ["accept"], third);
    await q.refuse(p, 105);
    // The vault cannot claim the loan of the third person, and no other multisig the loan of the vault.
    p = await q.propose([ix(PROGRAM, [sr(q.vault), w(d.l)], [4])]);
    await q.refuse(p, 102);
    await step(d, ["claim"], third, DEFAULT);
    await finish(d, stranger, DEFAULT);
    // The vault wants to cancel its own offer, but it is taken before.
    d = new Deal(q.vault, other.publicKey, LENDER, kind, ++n, 0);
    await q.step(d, "create");
    p = await q.propose(d.calls("cancel"));
    await step(d, ["accept"], other);
    await q.refuse(p, 105);
    p = await thieves.propose([ix(PROGRAM, [sr(thieves.vault), w(d.l)], [4])]);
    await thieves.refuse(p, 102);
    await q.step(d, "claim", DEFAULT);
    await finish(d, stranger, DEFAULT);
  }
  // One vote is not enough, and a create that was approved still works much later.
  const d = new Deal(q.vault, other.publicKey, BORROWER, USDC, 20, 0);
  const p = await q.propose(d.calls("create", q.vault), 1);
  await q.refuse(p, NOT_APPROVED);
  await ok([q.voter], [sq.instructions.proposalApprove({ multisigPda: q.q, transactionIndex: p, member: q.voter.publicKey })]);
  await sleep(4000);
  await q.execute(p, d, ["create"]);
  await q.step(d, "cancel", CANCEL);
  await finish(d, stranger, CANCEL);
  assert.equal(n, 6);
  return "6 loans that changed under a proposal, and a late create";
}

/// The borrower has no USDC account when the approved accept is executed. The executor creates it in front of
/// the execution, in the same transaction and with his own money; the proposal stays as it was approved.
async function a_borrower_without_an_account() {
  const q = await Squad.open(), [stranger] = await wallets(1), borrower = Keypair.generate(), b = borrower.publicKey;
  await ok([issuer], [SystemProgram.transfer({ fromPubkey: issuer.publicKey, toPubkey: b, lamports: WEALTH })]);
  const d = new Deal(b, q.vault, BORROWER, USDC, 1, 0);
  await step(d, ["create"], borrower);
  const n = await q.propose(d.calls("accept", q.vault));
  await q.refuse(n, 109);
  const e = q.executor.publicKey;
  const r = await ok([q.executor], [prepare(e, b), await q.execution(n)]);
  const want = d.expect(fee(e), "accept");
  flow(want, SOL, e, at(b), ru);
  assert.deepEqual(r.moves, want);
  await q.step(d, "claim", DEFAULT);
  await finish(d, stranger, DEFAULT);
  return "refused without the account, executed with it";
}
/// The other side has deployed a program at the address of its own wallet. The network refuses SOL for such
/// an address when another program made the call: the vault can neither accept its offer nor pay it out by a
/// proposal. It loses nothing by that, and sent directly the payout works.
async function a_borrower_with_a_program() {
  const q = await Squad.open(), [wallet, sponsor, stranger] = await wallets(3);
  const x = wallet.publicKey, dir = path.dirname(issuerFile);
  const active = new Deal(x, q.vault, BORROWER, USDC, 1, 3600), offer = new Deal(x, q.vault, BORROWER, SOL, 2, 3600);
  await step(active, ["create"], wallet);
  await q.step(active, "accept");
  await step(offer, ["create"], wallet);
  // The deployment needs an empty address.
  const lamports = await c.getBalance(x);
  await ok([sponsor, wallet], [SystemProgram.transfer({ fromPubkey: x, toPubkey: sponsor.publicKey, lamports })]);
  const file = (name, k) => { const f = `${dir}/${name}.json`; fs.writeFileSync(f, JSON.stringify([...k.secretKey])); return f; };
  execFileSync("solana", ["--config", `${dir}/cli.yml`, "--keypair", file("sponsor", sponsor),
    "program", "deploy", "--use-rpc", "--program-id", file("wallet", wallet), process.env.LOAN_PROGRAM], { stdio: "pipe" });
  assert((await c.getAccountInfo(x)).executable);

  const n = await q.propose(offer.calls("accept", q.vault));
  const refusedByNetwork = async (n) => {
    const r = await send([q.executor], [await q.execution(n)], false);
    assert.deepEqual(r.err, { InstructionError: [1, "ExternalAccountLamportSpend"] });
    assert.deepEqual(r.moves, fee(q.executor.publicKey));
    refused++;
  };
  await refusedByNetwork(n);
  assert.equal(await phase(offer), 1);
  await q.step(active, "repay", REPAID);
  await refusedByNetwork(await q.propose(active.calls("sol", q.vault, REPAID)));
  await finish(active, stranger, REPAID);
  // Another wallet can accept the offer directly, and the owner of the program gets his SOL.
  const direct = new Deal(x, stranger.publicKey, BORROWER, SOL, 2, 3600);
  await step(direct, ["accept"], stranger);
  await q.step(direct, "repay", REPAID);
  await finish(direct, stranger, REPAID);
  return "2 calls by the multisig refused by the network, all paid out directly";
}

// The validator really runs the given Squads program.
await ok([issuer], [prepare(issuer.publicKey, TREASURY), SystemProgram.transfer({ fromPubkey: issuer.publicKey, toPubkey: TREASURY, lamports: 1_000_000_000 })]);
const squads = await c.getAccountInfo(sq.PROGRAM_ID);
assert(squads.executable);
const elf = (await c.getAccountInfo(new PublicKey(squads.data.subarray(4)))).data.subarray(45);
assert(elf.equals(fs.readFileSync(process.env.SQUADS_PROGRAM)), "another Squads program");
console.log(`rent: ${rl} for a loan, ${ru} for a token account`);
const scenes = {
  vault_as_maker: () => every_role(true),
  vault_as_taker: () => every_role(false),
  cancelled_and_replaced, pays_for_others, early_and_late, changed_meanwhile, a_borrower_without_an_account,
  a_borrower_with_a_program,
};
let bad = 0;
await Promise.all(Object.entries(scenes).map(async ([name, scene]) => {
  const start = Date.now(), time = () => `${Math.round((Date.now() - start) / 1000)} s`;
  try {
    const text = await scene();
    console.log(`PASS ${name} (${time()}): ${text}`);
  } catch (e) {
    bad++;
    console.log(`FAIL ${name} (${time()}): ${e.stack}`);
  }
}));
console.log(`${sent} transactions in blocks read back, ${refused} of them refusals`);
console.log(`${Object.keys(scenes).length - bad} scenes passed, ${bad} failed`);
process.exit(bad ? 1 : 0);
