//! Calls, accounts and a small network for the tests of Solo Loan, written from DESIGN-V2.md.
pub mod model;
use litesvm::LiteSVM;
use solana_account::Account;
pub use solana_address::Address as K;
use solana_instruction::{AccountMeta as M, Instruction as I};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction::TransactionError;

/// 32 different bytes, so that a program which compares the wrong bytes of its own address is noticed.
pub const PROGRAM: K = K::new_from_array(*b"0123456789abcdefghijklmnopqrstuv");
pub const SYSTEM: K = K::new_from_array([0; 32]);
pub const TOKEN: K = K::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const ATA: K = K::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
/// LOAN_TREASURY in the environment: the tests are for the mainnet build with this treasury. Else for devnet.
const MAINNET: Option<&str> = option_env!("LOAN_TREASURY");
pub const MINT: K = K::from_str_const(match MAINNET {
    Some(_) => "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v",
    None => "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU",
});
pub const TREASURY: K = K::from_str_const(match MAINNET {
    Some(k) => k,
    None => "7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5",
});

pub const BORROWER: u8 = 0;
pub const LENDER: u8 = 1;
pub const SOL: u8 = 0;
pub const USDC: u8 = 1;
pub const LEN: usize = 129;
pub const NOW: i64 = 1_800_000_000;

pub fn w(k: K) -> M {
    M::new(k, false)
}
pub fn s(k: K) -> M {
    M::new(k, true)
}
pub fn sr(k: K) -> M {
    M::new_readonly(k, true)
}
pub fn ro(k: K) -> M {
    M::new_readonly(k, false)
}
pub fn ix(program_id: K, accounts: Vec<M>, data: Vec<u8>) -> I {
    I {
        program_id,
        accounts,
        data,
    }
}
/// The USDC account of `k`.
pub fn at(k: K) -> K {
    K::find_program_address(&[k.as_ref(), TOKEN.as_ref(), MINT.as_ref()], &ATA).0
}
pub fn loan(maker: K, id: u64) -> K {
    K::find_program_address(&[b"loan", maker.as_ref(), &id.to_le_bytes()], &PROGRAM).0
}
/// CreateIdempotent of the USDC account of `k`, paid by `payer`.
pub fn prepare(payer: K, k: K) -> I {
    ix(
        ATA,
        vec![s(payer), w(at(k)), ro(k), ro(MINT), ro(SYSTEM), ro(TOKEN)],
        vec![1],
    )
}
pub fn sol(from: K, to: K, x: u64) -> I {
    ix(SYSTEM, vec![s(from), w(to)], [&[2, 0, 0, 0], &x.to_le_bytes()[..]].concat())
}
pub fn usdc(from: K, to: K, x: u64) -> I {
    ix(TOKEN, vec![w(at(from)), w(at(to)), s(from)], [&[3], &x.to_le_bytes()[..]].concat())
}
/// Gives the USDC account of `k` to `to`.
pub fn give_account(k: K, from: K, to: K) -> I {
    ix(TOKEN, vec![w(at(k)), sr(from)], [&[6, 2, 1], to.as_ref()].concat())
}
/// The issuer freezes (10) or thaws (11) the USDC account of `k`.
pub fn stop(issuer: K, k: K, tag: u8) -> I {
    ix(TOKEN, vec![w(at(k)), ro(MINT), sr(issuer)], vec![tag])
}

#[derive(Clone, Copy, Debug)]
pub struct Deal {
    pub maker: K,
    pub taker: K,
    pub side: u8,
    pub kind: u8,
    pub p: u64,
    pub c: u64,
    pub r: u64,
    pub t: u32,
    pub id: u64,
}
impl Deal {
    pub fn l(&self) -> K {
        loan(self.maker, self.id)
    }
    pub fn borrower(&self) -> K {
        if self.side == BORROWER { self.maker } else { self.taker }
    }
    pub fn lender(&self) -> K {
        if self.side == LENDER { self.maker } else { self.taker }
    }
    pub fn fee(&self) -> u64 {
        self.p.div_ceil(100)
    }
    pub fn terms(&self) -> Vec<u8> {
        let mut d = vec![self.side, self.kind];
        for x in [self.p, self.c, self.r] {
            d.extend(x.to_le_bytes())
        }
        d.extend(self.t.to_le_bytes());
        d
    }
    fn to(k: K, coin: u8) -> M {
        w(if coin == SOL { k } else { at(k) })
    }
    pub fn create(&self) -> I {
        let l = self.l();
        ix(
            PROGRAM,
            vec![s(self.maker), w(l), w(at(l)), w(at(self.maker)), ro(SYSTEM), ro(TOKEN)],
            [&[0], &self.id.to_le_bytes()[..], &self.terms()].concat(),
        )
    }
    pub fn cancel(&self) -> I {
        ix(PROGRAM, vec![sr(self.maker), w(self.l())], vec![1])
    }
    pub fn accept(&self) -> I {
        let l = self.l();
        ix(
            PROGRAM,
            vec![
                s(self.taker),
                w(l),
                w(at(l)),
                w(at(self.taker)),
                Self::to(self.borrower(), self.kind),
                Self::to(TREASURY, self.kind),
                ro(SYSTEM),
                ro(TOKEN),
            ],
            [&[2], &self.terms()[..]].concat(),
        )
    }
    pub fn repay(&self, payer: K) -> I {
        let l = self.l();
        ix(
            PROGRAM,
            vec![s(payer), w(l), w(at(l)), w(at(payer)), ro(SYSTEM), ro(TOKEN)],
            [&[3], &self.terms()[..], self.borrower().as_ref()].concat(),
        )
    }
    pub fn claim(&self) -> I {
        ix(PROGRAM, vec![sr(self.lender()), w(self.l())], vec![4])
    }
    pub fn pay(&self, coin: u8, to: K) -> I {
        let l = self.l();
        let mut a = vec![w(l), Self::to(to, coin)];
        if coin == USDC {
            a.extend([w(at(l)), ro(TOKEN)])
        }
        ix(PROGRAM, a, vec![5, coin])
    }
    pub fn refund(&self) -> I {
        ix(PROGRAM, vec![w(self.l()), w(self.maker)], vec![6])
    }
}

/// Why a transaction failed: a program error code, or anything else in words.
#[derive(Debug, PartialEq, Clone)]
pub enum No {
    Code(u32),
    Other(String),
}

pub struct Env {
    pub vm: LiteSVM,
    /// fee payer and issuer, then four people
    pub keys: Vec<Keypair>,
}
impl Env {
    pub fn new() -> Self {
        let mut vm = LiteSVM::new();
        let file = |name: &str, default: &str| {
            let path = std::env::var(name).unwrap_or_else(|_| default.into());
            std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
        };
        let fixtures = "../artifacts/token-fixtures";
        for (k, bytes) in [
            (PROGRAM, file("LOAN_PROGRAM", "../program/target/deploy/solo_loan.so")),
            (TOKEN, file("LOAN_TOKEN", &format!("{fixtures}/p-token-1.0.0.so"))),
            (ATA, file("LOAN_ATA", &format!("{fixtures}/spl_associated_token_account-1.1.1.so"))),
        ] {
            vm.add_program(k, &bytes).expect("the program does not load")
        }
        let keys: Vec<_> = (0..5).map(|_| Keypair::new()).collect();
        let issuer = keys[0].pubkey();
        // The mint as the devnet has it, with our own issuer.
        let mut data = vec![0; 82];
        data[0] = 1;
        data[4..36].copy_from_slice(issuer.as_ref());
        data[44] = 6;
        data[45] = 1;
        data[46] = 1;
        data[50..].copy_from_slice(issuer.as_ref());
        let mint = Account { lamports: 2_000_000, owner: TOKEN, data, ..Account::default() };
        vm.set_account(MINT, mint).unwrap();
        let mut e = Self { vm, keys };
        e.time(NOW);
        for k in [issuer, TREASURY].into_iter().chain(e.people()) {
            e.vm.airdrop(&k, 100_000_000_000).unwrap();
            e.ok(&[prepare(issuer, k)]);
            if k != TREASURY {
                let d = [&[7], &1_000_000_000_000u64.to_le_bytes()[..]].concat();
                e.ok(&[ix(TOKEN, vec![w(MINT), w(at(k)), sr(issuer)], d)])
            }
        }
        e
    }
    pub fn issuer(&self) -> K {
        self.keys[0].pubkey()
    }
    pub fn people(&self) -> Vec<K> {
        self.keys[1..].iter().map(|k| k.pubkey()).collect()
    }
    /// Offer between the first two people.
    pub fn deal(&self, side: u8, kind: u8) -> Deal {
        let p = self.people();
        Deal {
            maker: p[0],
            taker: p[1],
            side,
            kind,
            p: 1_000_000_001,
            c: 2_000_000_003,
            r: 1_100_000_007,
            t: 1000,
            id: 7,
        }
    }
    /// Creates the loan's USDC account and the offer, as an app does.
    pub fn open(&mut self, d: &Deal) {
        self.ok(&[prepare(d.maker, d.l()), d.create()])
    }
    pub fn time(&mut self, t: i64) {
        let mut c = self.vm.get_sysvar::<solana_clock::Clock>();
        c.unix_timestamp = t;
        self.vm.set_sysvar(&c)
    }
    pub fn rent(&mut self, per_byte: u64) {
        let mut r = self.vm.get_sysvar::<solana_rent::Rent>();
        r.lamports_per_byte = per_byte;
        self.vm.set_sysvar(&r)
    }
    pub fn minimum(&self, len: usize) -> u64 {
        self.vm.get_sysvar::<solana_rent::Rent>().minimum_balance(len)
    }
    pub fn try_with(&mut self, list: &[I], extra: &[&Keypair]) -> Result<(), No> {
        self.vm.expire_blockhash();
        let needs = |k: K| list.iter().flat_map(|i| &i.accounts).any(|a| a.is_signer && a.pubkey == k);
        let payer = self.keys[0].pubkey();
        let signers: Vec<&Keypair> = self
            .keys
            .iter()
            .chain(extra.iter().copied())
            .filter(|k| k.pubkey() == payer || needs(k.pubkey()))
            .collect();
        let tx = Transaction::new_signed_with_payer(list, Some(&payer), &signers, self.vm.latest_blockhash());
        let keys: Vec<K> = list.iter().flat_map(|i| &i.accounts).map(|a| a.pubkey).filter(|k| *k != payer).collect();
        let before: Vec<_> = keys.iter().map(|k| self.vm.get_account(k)).collect();
        match self.vm.send_transaction(tx) {
            Ok(_) => Ok(()),
            Err(e) => {
                let after: Vec<_> = keys.iter().map(|k| self.vm.get_account(k)).collect();
                assert!(before == after, "a refused call changed an account");
                Err(match e.err {
                    TransactionError::InstructionError(_, InstructionError::Custom(c)) => No::Code(c),
                    other => No::Other(format!("{other:?}")),
                })
            }
        }
    }
    pub fn try_(&mut self, list: &[I]) -> Result<(), No> {
        self.try_with(list, &[])
    }
    #[track_caller]
    pub fn ok(&mut self, list: &[I]) {
        let r = self.try_(list);
        assert!(r.is_ok(), "refused: {r:?}")
    }
    #[track_caller]
    pub fn no(&mut self, code: u32, list: &[I]) {
        assert_eq!(self.try_(list), Err(No::Code(code)))
    }
    pub fn lamports(&self, k: K) -> u64 {
        self.vm.get_balance(&k).unwrap_or(0)
    }
    pub fn usdc(&self, k: K) -> u64 {
        match self.vm.get_account(&at(k)) {
            Some(a) if a.data.len() == 165 => u64::from_le_bytes(a.data[64..72].try_into().unwrap()),
            _ => 0,
        }
    }
    pub fn bal(&self, k: K, coin: u8) -> i128 {
        (if coin == SOL { self.lamports(k) } else { self.usdc(k) }) as i128
    }
    pub fn state(&self, d: &Deal) -> Vec<u8> {
        self.vm.get_account(&d.l()).map(|a| a.data).unwrap_or_default()
    }
    pub fn exists(&self, k: K) -> bool {
        self.lamports(k) > 0
    }
}
impl Default for Env {
    fn default() -> Self {
        Self::new()
    }
}
