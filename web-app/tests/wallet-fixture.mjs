// Test doubles only: Wallet Standard providers that run in the page, and a small devnet that runs in
// the test. No keys of real wallets, no network.
import assert from "node:assert/strict";
import {
  getAddressDecoder,
  getAddressEncoder,
  getBase58Encoder,
  getCompiledTransactionMessageDecoder,
  getProgramDerivedAddress,
  getSignatureFromTransaction,
  getTransactionDecoder,
} from "@solana/kit";

export function providers(keys) {
  window.addEventListener("wallet-standard:app-ready", ({ detail }) => {
    window.approvals = [];
    window.connectionRequests = [];
    window.setProviderAccounts = {};
    keys.forEach(([name, address], i) => {
      const account = {
        address,
        chains: ["solana:devnet"],
        features: ["solana:signTransaction"],
      };
      const wallet = {
        name,
        accounts: sessionStorage.getItem("mock-connect") ? [] : [account],
        features: {
          "standard:connect": {
            connect: async (options) => {
              window.connectionRequests.push({
                name,
                silent: options?.silent === true,
              });
              if (window.failConnect)
                throw new Error("CONNECTION_PROVIDER_INTERNAL");
              if (window.delayConnect)
                await new Promise((resolve) => {
                  window.completeConnect = resolve;
                });
              if (sessionStorage.getItem("mock-connect") === "locked")
                throw new Error("Wallet locked");
              wallet.accounts = [account];
              if (window.reconnectPhantom && name === "Phantom")
                window.choosePhantom(address);
              return { accounts: wallet.accounts };
            },
          },
          "standard:events": {
            on: (_, notify) => {
              const update = (addresses, notifyChange = true) => {
                wallet.accounts = addresses.map((address) => ({
                  ...account,
                  address,
                }));
                if (notifyChange) notify({ accounts: wallet.accounts });
              };
              window.setProviderAccounts[name] = update;
              if (i === 0)
                window.switchWallet = (address) =>
                  update(address ? [address] : []);
              return () => {
                delete window.setProviderAccounts[name];
              };
            },
          },
          "solana:signTransaction": {
            supportedTransactionVersions: [0],
            signTransaction: async ({
              account: signer,
              transaction,
              chain,
            }) => {
              window.approvals.push(name);
              if (window.pauseApproval)
                await new Promise((resolve) => {
                  window.releaseApproval = resolve;
                });
              if (window.rejectLoan)
                throw Error("Wallet rejected SIGNER_INTERNAL");
              const signedTransaction = new Uint8Array(
                await window.signFixture(
                  signer.address,
                  chain,
                  Array.from(transaction),
                ),
              );
              if (window.alterMessage)
                signedTransaction[signedTransaction.length - 1] ^= 1;
              if (window.invalidSignature) signedTransaction[1] ^= 1;
              return [{ signedTransaction }];
            },
          },
        },
      };
      detail.register(wallet);
    });
  });
}

// ------------------------------------------------------------------ devnet

// Written down again from the guide of the program, on purpose. If the app and this file took the
// addresses, layouts and account lists from the same code, a mistake there would stay invisible.
export const LOAN = "8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K";
export const TREASURY = "7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5";
export const USDC = "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU";
export const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const ATA = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL";
const SYSTEM = "11111111111111111111111111111111";
const LOADER = "BPFLoaderUpgradeab1e11111111111111111111111";
const GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const CLOCK = "SysvarC1ock11111111111111111111111111111111";

const encode = (key) => Buffer.from(getAddressEncoder().encode(key));
const keyAt = (d, i) => getAddressDecoder().decode(d.subarray(i, i + 32));
const u64 = (n) => {
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(n);
  return b;
};
// The price per byte that devnet asks for at present.
export const rent = (bytes) => BigInt((128 + bytes) * 2575);
export const feeOf = (principal) => (principal + 99n) / 100n;

export const loanAddress = (maker, id) =>
  getProgramDerivedAddress({
    programAddress: LOAN,
    seeds: [Buffer.from("loan"), encode(maker), u64(id)],
  });
const atas = new Map();
export async function ata(owner) {
  if (!atas.has(owner))
    atas.set(
      owner,
      (
        await getProgramDerivedAddress({
          programAddress: ATA,
          seeds: [encode(owner), encode(TOKEN), encode(USDC)],
        })
      )[0],
    );
  return atas.get(owner);
}

// terms: { side: 0 borrower | 1 lender, kind: 0 SOL | 1 USDC, P, C, R, T }
export function termBytes({ side, kind, P, C, R, T }) {
  const time = Buffer.alloc(4);
  time.writeUInt32LE(T);
  return Buffer.concat([
    Buffer.from([side, kind]),
    u64(P),
    u64(C),
    u64(R),
    time,
  ]);
}

// Every instruction of section 4 of the guide: accounts as [key, marks].
export const instructions = {
  createAta: async (payer, owner) => ({
    program: ATA,
    accounts: [
      [payer, "sw"],
      [await ata(owner), "w"],
      [owner, ""],
      [USDC, ""],
      [SYSTEM, ""],
      [TOKEN, ""],
    ],
    data: Buffer.from([1]),
  }),
  create: async (maker, id, terms) => {
    const [L] = await loanAddress(maker, id);
    return {
      program: LOAN,
      accounts: [
        [maker, "sw"],
        [L, "w"],
        [await ata(L), "w"],
        [await ata(maker), "w"],
        [SYSTEM, ""],
        [TOKEN, ""],
      ],
      data: Buffer.concat([Buffer.from([0]), u64(id), termBytes(terms)]),
    };
  },
  cancel: (maker, L) => ({
    program: LOAN,
    accounts: [
      [maker, "s"],
      [L, "w"],
    ],
    data: Buffer.from([1]),
  }),
  accept: async (taker, L, terms, borrower) => ({
    program: LOAN,
    accounts: [
      [taker, "sw"],
      [L, "w"],
      [await ata(L), "w"],
      [await ata(taker), "w"],
      [terms.kind ? await ata(borrower) : borrower, "w"],
      [terms.kind ? await ata(TREASURY) : TREASURY, "w"],
      [SYSTEM, ""],
      [TOKEN, ""],
    ],
    data: Buffer.concat([Buffer.from([2]), termBytes(terms)]),
  }),
  repay: async (payer, L, terms, borrower) => ({
    program: LOAN,
    accounts: [
      [payer, "sw"],
      [L, "w"],
      [await ata(L), "w"],
      [await ata(payer), "w"],
      [SYSTEM, ""],
      [TOKEN, ""],
    ],
    data: Buffer.concat([Buffer.from([3]), termBytes(terms), encode(borrower)]),
  }),
  claim: (lender, L) => ({
    program: LOAN,
    accounts: [
      [lender, "s"],
      [L, "w"],
    ],
    data: Buffer.from([4]),
  }),
  paySol: (L, to) => ({
    program: LOAN,
    accounts: [
      [L, "w"],
      [to, "w"],
    ],
    data: Buffer.from([5, 0]),
  }),
  payUsdc: async (L, to) => ({
    program: LOAN,
    accounts: [
      [L, "w"],
      [await ata(to), "w"],
      [await ata(L), "w"],
      [TOKEN, ""],
    ],
    data: Buffer.from([5, 1]),
  }),
  refund: (L, maker) => ({
    program: LOAN,
    accounts: [
      [L, "w"],
      [maker, "w"],
    ],
    data: Buffer.from([6]),
  }),
};

export function decodeMessage(bytes) {
  const m = getCompiledTransactionMessageDecoder().decode(bytes);
  assert(!m.addressTableLookups?.length, "Unexpected lookup table");
  const {
    numSignerAccounts: signers,
    numReadonlySignerAccounts: readSigners,
    numReadonlyNonSignerAccounts: readOthers,
  } = m.header;
  const keys = m.staticAccounts;
  const marks = (i) =>
    (i < signers ? "s" : "") +
    ((i < signers ? i < signers - readSigners : i < keys.length - readOthers)
      ? "w"
      : "");
  return {
    payer: keys[0],
    signers: keys.slice(0, signers),
    instructions: m.instructions.map((ix) => ({
      program: keys[ix.programAddressIndex],
      accounts: (ix.accountIndices ?? []).map((i) => [keys[i], marks(i)]),
      data: Buffer.from(ix.data ?? []),
    })),
  };
}
// The whole message, nothing more and nothing less. One account has the same marks in all
// instructions of a message, and the payer of the fee always signs and is writable.
export function assertMessage(message, payer, expected) {
  const union = new Map([[payer, "sw"]]);
  for (const ix of expected)
    for (const [key, marks] of ix.accounts) {
      const all = (union.get(key) ?? "") + marks;
      union.set(
        key,
        (all.includes("s") ? "s" : "") + (all.includes("w") ? "w" : ""),
      );
    }
  const plain = (list, marks) =>
    list.map((ix) => ({
      program: ix.program,
      accounts: ix.accounts.map(([key, own]) => key + " " + marks(key, own)),
      data: ix.data.toString("hex"),
    }));
  assert.equal(message.payer, payer);
  assert.deepEqual(message.signers, [payer]);
  assert.deepEqual(
    plain(message.instructions, (_, own) => own),
    plain(expected, (key) => union.get(key)),
  );
}

const refuse = (reason) => {
  throw Object.assign(Error("Refused"), {
    reason: typeof reason === "number" ? { Custom: reason } : reason,
  });
};
const must = (ok, reason) => ok || refuse(reason);

// One instruction against a copy of the accounts, by the rules of the real programs.
async function execute(state, ix, now) {
  const key = (i) => ix.accounts[i][0];
  const signed = (i) => ix.accounts[i][1].includes("s");
  const account = (k) =>
    state.get(k) ?? {
      owner: SYSTEM,
      lamports: 0n,
      data: Buffer.alloc(0),
      executable: false,
    };
  const writable = (k) =>
    must(
      ix.accounts.some(([a, marks]) => a === k && marks.includes("w")),
      "PrivilegeEscalation",
    );
  const add = (k, amount) => {
    writable(k);
    const a = account(k);
    must(a.lamports + amount >= 0n, 1);
    state.set(k, { ...a, lamports: a.lamports + amount });
  };
  const pay = (from, to, amount) => {
    const a = account(from);
    must(a.owner === SYSTEM && !a.data.length, "InvalidArgument");
    must(a.lamports >= amount, 1);
    add(from, -amount);
    add(to, amount);
  };
  const create = (payer, k, owner, data) => {
    const a = account(k);
    must(a.owner === SYSTEM && !a.data.length, 0);
    const missing = rent(data.length) - a.lamports;
    if (missing > 0n) pay(payer, k, missing);
    state.set(k, { ...account(k), owner, data });
  };
  const token = (k) => {
    const a = account(k);
    must(a.owner === TOKEN && a.data.length === 165 && a.data[108], 109);
    return a.data;
  };
  const move = (from, to, authority, amount) => {
    const [a, b] = [token(from), token(to)];
    writable(from);
    writable(to);
    must(keyAt(a, 32) === authority, 4);
    must(a[108] === 1 && b[108] === 1, 17);
    must(a.readBigUInt64LE(64) >= amount, 1);
    a.writeBigUInt64LE(a.readBigUInt64LE(64) - amount, 64);
    b.writeBigUInt64LE(b.readBigUInt64LE(64) + amount, 64);
  };

  if (ix.program === SYSTEM) {
    must(ix.data.readUInt32LE(0) === 2 && ix.data.length === 12, "InvalidData");
    must(signed(0), "MissingRequiredSignature");
    return pay(key(0), key(1), ix.data.readBigUInt64LE(4));
  }
  if (ix.program === ATA) {
    must(ix.data.equals(Buffer.from([1])), "InvalidInstructionData");
    const [payer, target, owner, mint] = ix.accounts.map(([k]) => k);
    must(target === (await ata(owner)) && mint === USDC, "InvalidSeeds");
    if (account(target).owner === TOKEN)
      return must(keyAt(token(target), 32) === owner, "IllegalOwner");
    const data = Buffer.alloc(165);
    data.set(encode(USDC));
    data.set(encode(owner), 32);
    data[108] = 1;
    return create(payer, target, TOKEN, data);
  }
  must(ix.program === LOAN, "UnsupportedProgramId");

  // Solo Loan v2, action by action as in actions.rs and logic.rs.
  const { data: d } = ix;
  const action = d[0];
  must(d.length === [39, 1, 31, 63, 1, 2, 1][action], 101);
  const usdcPayout = action === 5 && d[1] === 1;
  must(
    ix.accounts.length === [6, 2, 8, 6, 2, usdcPayout ? 4 : 2, 2][action],
    102,
  );
  if (action <= 4) must(signed(0), 103);
  const L = key(action <= 4 ? 1 : 0);
  const U = await ata(L);
  if ([0, 2, 3].includes(action) || usdcPayout) must(key(2) === U, 102);
  writable(L);
  // Coins that enter: from the signer. Coins that leave: only to the address itself, or its ATA.
  const bring = (kind, amount) => {
    if (!amount) return;
    if (kind) move(key(3), U, key(0), amount);
    else pay(key(0), L, amount);
  };
  const send = async (kind, place, to, amount) => {
    if (!amount) return;
    must(key(place) === (kind ? await ata(to) : to), 102);
    if (!kind) {
      add(L, -amount);
      return add(to, amount);
    }
    must(keyAt(token(key(place)), 32) === to, 109);
    move(U, key(place), L, amount);
  };
  if (action === 0) {
    const [address, bump] = await loanAddress(key(0), d.readBigUInt64LE(1));
    must(address === L, 102);
    must(d[9] <= 1 && d[10] <= 1, 101);
    token(U);
    const st = Buffer.alloc(129);
    st[0] = 1;
    d.copy(st, 1, 9, 39);
    st.set(encode(key(0)), 47);
    st.set(encode(key(0)), 79);
    d.copy(st, 111, 1, 9);
    st[119] = bump;
    const [P, C] = [st.readBigUInt64LE(3), st.readBigUInt64LE(11)];
    const [kind, amount] = d[9] ? [d[10], P + feeOf(P)] : [1 - d[10], C];
    if (!kind) st.writeBigUInt64LE(amount, 120);
    create(key(0), L, LOAN, st);
    return bring(kind, amount);
  }
  const loan = account(L);
  must(loan.owner === LOAN && loan.data.length === 129, 104);
  const st = loan.data;
  const [side, kind] = [st[1], st[2]];
  const [P, C, R] = [3, 11, 19].map((i) => st.readBigUInt64LE(i));
  const over = st[0] >= 3;
  const finish = (phase) => {
    st[0] = phase;
    st.writeBigInt64LE(now, 39);
  };
  const receiver = (coin) =>
    keyAt(st, (st[0] === 4) !== (coin === kind) ? 79 : 47);
  if (action === 1) {
    must(st[0] === 1, 105);
    must(keyAt(st, side ? 79 : 47) === key(0), 102);
    finish(5);
  } else if (action === 2) {
    must(st[0] === 1, 105);
    must(st.subarray(1, 31).equals(d.subarray(1)), 106);
    st.set(encode(key(0)), side ? 47 : 79);
    st.writeBigInt64LE(now + BigInt(st.readUInt32LE(27)), 31);
    st.writeBigUInt64LE(kind ? C : 0n, 120);
    st[0] = 2;
    if (side) bring(1 - kind, C);
    else bring(kind, P + feeOf(P));
    await send(kind, 4, keyAt(st, 47), P);
    await send(kind, 5, TREASURY, feeOf(P));
  } else if (action === 3) {
    must(st[0] === 2, 105);
    must(st.subarray(1, 31).equals(d.subarray(1, 31)), 106);
    must(st.subarray(47, 79).equals(d.subarray(31)), 106);
    if (!kind) st.writeBigUInt64LE(R, 120);
    finish(3);
    bring(kind, R);
  } else if (action === 4) {
    must(st[0] === 2, 105);
    must(keyAt(st, 79) === key(0), 102);
    must(now >= st.readBigInt64LE(31), 107);
    finish(4);
  } else {
    must(over, 105);
    if (usdcPayout) {
      st[128] = 1;
      const all = token(U).readBigUInt64LE(64);
      await send(1, 1, receiver(1), all);
      const { lamports } = account(U);
      state.delete(U);
      add(L, lamports);
    } else if (action === 5) {
      const owed = st.readBigUInt64LE(120);
      st.writeBigUInt64LE(0n, 120);
      await send(0, 1, receiver(0), owed);
    } else {
      must(!st.readBigUInt64LE(120) && st[128], 105);
      const spare = account(L).lamports - rent(129);
      if (spare > 0n) await send(0, 1, keyAt(st, side ? 79 : 47), spare);
    }
  }
}

export function devnet() {
  const program = {
    owner: LOADER,
    lamports: 1n,
    data: Buffer.alloc(0),
    executable: true,
  };
  const mint = Buffer.alloc(82);
  mint[44] = 6;
  mint[45] = 1;
  let state = new Map([
    [LOAN, program],
    [USDC, { owner: TOKEN, lamports: rent(82), data: mint, executable: false }],
  ]);
  const statuses = new Map();
  const net = {
    now: BigInt(Math.floor(Date.now() / 1000)),
    sends: 0,
    // Counters, to see whether a page reads again.
    searches: 0,
    loanReads: 0,
    // Faults that a test can switch on.
    fail: {},
    // Loans that one server does not know, by server: rpc or witness.
    missing: { rpc: new Set(), witness: new Set() },
    // Accounts that the first server shows falsely.
    lies: new Map(),
    slowSearch: undefined,
    slowClock: 0,
    heldSearches: 0,
    unexpected: [],

    get: (key) => state.get(key),
    delete: (key) => state.delete(key),
    set: (key, account) =>
      state.set(key, { executable: false, lamports: rent(0), ...account }),
    fund: (key, lamports) =>
      net.set(key, { owner: SYSTEM, lamports, data: Buffer.alloc(0) }),
    async usdc(owner, amount, { holder = owner, frozen = false } = {}) {
      const data = Buffer.alloc(165);
      data.set(encode(USDC));
      data.set(encode(holder), 32);
      data.writeBigUInt64LE(amount, 64);
      data[108] = frozen ? 2 : 1;
      net.set(await ata(owner), { owner: TOKEN, lamports: rent(165), data });
    },
    usdcOf: async (owner) =>
      state.get(await ata(owner))?.data.readBigUInt64LE(64),
    solOf: (key) => state.get(key)?.lamports ?? 0n,
    status: (signature, err = null) =>
      statuses.set(signature, { slot: 900 + net.sends, err }),

    async run(list, payer, signers = 0) {
      const next = new Map(
        Array.from(state, ([k, a]) => [k, { ...a, data: Buffer.from(a.data) }]),
      );
      if (signers) {
        const a = next.get(payer);
        if (!a || a.lamports < 5000n * BigInt(signers))
          return { err: "InsufficientFundsForFee" };
        a.lamports -= 5000n * BigInt(signers);
      }
      for (const [i, ix] of list.entries())
        try {
          await execute(next, ix, net.now);
        } catch (error) {
          if (!error.reason) throw error;
          return { err: { InstructionError: [i, error.reason] } };
        }
      for (const [k, a] of next) {
        const before = state.get(k)?.lamports;
        if (!a.lamports) next.delete(k);
        else if (a.lamports !== before && a.lamports < rent(a.data.length))
          return { err: { InsufficientFundsForRent: { account_index: 0 } } };
      }
      return { err: null, next };
    },
    // Something that happened on the network without this app.
    async act(...list) {
      const { err, next } = await net.run(await Promise.all(list));
      assert.equal(err, null, JSON.stringify(err));
      state = next;
    },
    // A real offer, made by the program itself. The maker needs the money.
    async offer(maker, id, terms) {
      await net.act(
        instructions.createAta(maker, (await loanAddress(maker, id))[0]),
        instructions.create(maker, id, terms),
      );
      const [L] = await loanAddress(maker, id);
      const loan = {
        key: L,
        maker,
        terms,
        get data() {
          return state.get(L).data;
        },
        accept: async (taker) => {
          loan.borrower = terms.side ? taker : maker;
          loan.lender = terms.side ? maker : taker;
          await net.act(
            instructions.createAta(taker, loan.borrower),
            instructions.accept(taker, L, terms, loan.borrower),
          );
          return loan;
        },
        repay: (payer) =>
          net.act(instructions.repay(payer, L, terms, loan.borrower)),
        claim: () => net.act(instructions.claim(loan.lender, L)),
        cancel: () => net.act(instructions.cancel(maker, L)),
      };
      return loan;
    },

    async fetchImpl(target, init) {
      const witness = target.hostname === "api.devnet.solana.com";
      const server = witness ? "witness" : "rpc";
      const { method, params, id } = JSON.parse(init.body);
      const down = () => new Response("", { status: 503 });
      const json = (a) =>
        a && {
          owner: a.owner,
          executable: a.executable,
          lamports: Number(a.lamports),
          data: [a.data.toString("base64"), "base64"],
        };
      const read = (k) => {
        if (k !== CLOCK)
          return json((!witness && net.lies.get(k)) || state.get(k)) ?? null;
        const data = Buffer.alloc(40);
        data.writeBigInt64LE(net.now, 32);
        return json({
          owner: "Sysvar1111111111111111111111111111111111111",
          lamports: 1n,
          executable: false,
          data,
        });
      };
      const wait = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
      const offers = ([, options]) => !options.filters[1].memcmp.offset;
      let result;
      switch (method) {
        case "getGenesisHash":
          result = net.fail.network ? SYSTEM : GENESIS;
          break;
        case "getAccountInfo":
          result = { value: read(params[0]) };
          break;
        case "getMultipleAccounts":
          // The second server only confirms a loan and a few USDC accounts.
          if (witness) assert(params[0].length <= 4);
          if (params[0][1] === CLOCK) {
            net.loanReads++;
            if (net.fail.clock) return down();
            if (net.slowClock) await wait(net.slowClock);
          }
          result = { value: params[0].map(read) };
          break;
        case "getMinimumBalanceForRentExemption":
          result = !witness && net.fail.costs ? 0 : Number(rent(params[0]));
          break;
        // Only the first provider knows pages. They are very small here.
        case "getProgramAccountsV2":
        case "getProgramAccounts": {
          assert.equal(method.endsWith("V2"), !witness && offers(params));
          net.searches++;
          const [owner, { filters }] = params;
          if (net.fail.search === true || net.fail.search === server)
            return down();
          const wanted = filters.map((f) =>
            f.memcmp
              ? [f.memcmp.offset, getBase58Encoder().encode(f.memcmp.bytes)]
              : f.dataSize,
          );
          if (
            net.slowSearch === true ||
            net.slowSearch === filters[1].memcmp.bytes
          ) {
            net.heldSearches++;
            await wait(650);
          }
          result = Array.from(state)
            .filter(
              ([k, a]) =>
                a.owner === owner &&
                !net.missing[server].has(k) &&
                wanted.every((f) =>
                  Array.isArray(f)
                    ? a.data
                        .subarray(f[0], f[0] + f[1].length)
                        .equals(Buffer.from(f[1]))
                    : a.data.length === f,
                ),
            )
            .map(([pubkey, a]) => ({ pubkey, account: json(a) }));
          if (method.endsWith("V2")) {
            const at = Number(params[1].paginationKey ?? 0);
            result = {
              accounts: result.slice(at, at + 3),
              paginationKey: at + 3 < result.length ? String(at + 3) : null,
            };
          }
          break;
        }
        case "getSignaturesForAddress":
          result = [];
          break;
        case "getLatestBlockhash":
          assert(witness);
          result = {
            context: { slot: 80 },
            value: { blockhash: SYSTEM, lastValidBlockHeight: 200 },
          };
          break;
        case "isBlockhashValid":
          assert.equal(params[0], SYSTEM);
          assert.equal(params[1].minContextSlot, 80);
          result = {
            context: { slot: 90 },
            value: !(net.fail.blockhash && witness),
          };
          break;
        case "getBlockHeight":
          result = 100;
          break;
        case "getFeeForMessage":
          result = { value: net.fail.costs ? 0 : 5000 };
          break;
        case "simulateTransaction":
        case "sendTransaction": {
          assert(!witness, "The second server must never get a transaction");
          const wire = Buffer.from(params[0], "base64");
          const tx = getTransactionDecoder().decode(wire);
          const message = decodeMessage(tx.messageBytes);
          const { err, next } = await net.run(
            message.instructions,
            message.payer,
            message.signers.length,
          );
          if (method === "simulateTransaction") {
            result = {
              value: {
                err: net.fail.simulation ?? err,
                logs: [],
                fee: net.fail.fee ? null : net.fail.costs ? 0 : wire[0] * 5000,
              },
            };
            break;
          }
          net.sends++;
          const signature = getSignatureFromTransaction(tx);
          if (net.fail.submission) {
            net.status(signature, { InstructionError: [0, "Custom"] });
            return down();
          }
          assert.equal(err, null, "Sent a transaction that cannot work");
          // Accepted by the server, refused by the network a moment later.
          if (net.fail.landing) net.status(signature, net.fail.landing);
          else {
            state = next;
            net.status(signature);
          }
          result = signature;
          break;
        }
        case "getSignatureStatuses": {
          if (net.fail.poll) return down();
          const known = statuses.get(params[0][0]);
          result = {
            context: { slot: 2000 },
            value: [
              known
                ? {
                    confirmationStatus: net.fail.confirmation
                      ? "processed"
                      : "finalized",
                    slot: known.slot + Number(!!(witness && net.fail.status)),
                    err: known.err,
                  }
                : null,
            ],
          };
          break;
        }
        case "getEpochInfo":
          result = { absoluteSlot: 90, blockHeight: 100 };
          break;
        default:
          net.unexpected.push(method);
          throw Error(method);
      }
      return Response.json({ jsonrpc: "2.0", id, result });
    },
  };
  return net;
}
