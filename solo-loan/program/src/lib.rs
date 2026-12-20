#![no_std]
use pinocchio::{
    cpi::{invoke_signed, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
#[cfg(not(feature = "no-entrypoint"))]
pinocchio::program_entrypoint!(process_instruction);
#[cfg(not(feature = "no-entrypoint"))]
pinocchio::no_allocator!();
#[cfg(not(feature = "no-entrypoint"))]
pinocchio::nostd_panic_handler!();

use pinocchio::{sysvars::clock::Clock, Resize};
type A = AccountView;
type K = Address;
type R<T> = Result<T, ProgramError>;
pub const SYSTEM: K = K::new_from_array([0; 32]);
pub const TOKEN: K = K::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const ATA: K = K::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
pub const SQUADS: K = K::from_str_const("SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf");
// Local test profile only.
pub const MINT: K = K::new_from_array([11; 32]);
pub const REV: K = K::new_from_array([12; 32]);
pub const REC: K = K::new_from_array([13; 32]);
pub const LEN: usize = 224;
pub const END: usize = 144;
fn err(n: u32) -> ProgramError {
    ProgramError::Custom(n)
}
fn check(ok: bool, n: u32) -> ProgramResult {
    if ok {
        Ok(())
    } else {
        Err(err(n))
    }
}
fn add(x: u64, y: u64) -> R<u64> {
    x.checked_add(y).ok_or(err(8))
}
fn sub(x: u64, y: u64) -> R<u64> {
    x.checked_sub(y).ok_or(err(8))
}
pub fn fee(p: u64) -> R<u64> {
    check(p > 0, 6)?;
    let f = p.div_ceil(100);
    add(p, f)?;
    Ok(f)
}
pub fn maturity(t: i64, d: i64) -> R<i64> {
    check(d > 0, 6)?;
    t.checked_add(d).ok_or(err(8))
}
pub fn decode(d: &[u8]) -> R<u8> {
    let op = *d.first().ok_or(err(1))?;
    check(
        match op {
            0 | 3 => d.len() == 85 && d[9] < 2 && d[10] < 2 && (d[83] == 1 || d[83..] == [0, 0]),
            1 | 2 | 5 | 7 | 9 => d.len() == 1,
            4 => d.len() == 2 && d[1] < 2,
            6 => d.len() == 2 && d[1] <= 2,
            8 => d.len() == 2 && (1..=2).contains(&d[1]),
            _ => false,
        },
        1,
    )?;
    Ok(op)
}
fn key(d: &[u8], i: usize) -> K {
    K::new_from_array(d[i..i + 32].try_into().unwrap())
}
fn num(d: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(d[i..i + 8].try_into().unwrap())
}
fn put(d: &mut [u8], i: usize, n: u64) {
    d[i..i + 8].copy_from_slice(&n.to_le_bytes())
}
fn derive(s: &[&[u8]], p: &K) -> R<(K, u8)> {
    K::try_find_program_address(s, p).ok_or(err(4))
}
pub fn loan(p: &K, b: &K, id: u64) -> R<(K, u8)> {
    derive(&[b"solo-loan", b.as_ref(), &id.to_le_bytes()], p)
}
pub fn hold(p: &K, l: &K) -> R<(K, u8)> {
    derive(&[b"repayment", l.as_ref()], p)
}
pub fn ata(k: &K) -> R<K> {
    Ok(derive(&[k.as_ref(), TOKEN.as_ref(), MINT.as_ref()], &ATA)?.0)
}
fn writable(a: &A) -> ProgramResult {
    check(a.is_writable() && !a.executable(), 3)
}
fn signed(a: &A) -> ProgramResult {
    writable(a)?;
    check(a.is_signer(), 3)
}
fn system(a: &A) -> ProgramResult {
    check(
        a.owner() == SYSTEM && a.data_len() == 0 && !a.executable(),
        4,
    )
}
fn target(a: &A, k: K) -> ProgramResult {
    check(a.address() == &k && a.executable(), 4)
}
fn dest(a: &A, k: K) -> ProgramResult {
    writable(a)?;
    check(a.address() == &k, 4)
}
fn party(k: K) -> ProgramResult {
    check(![SYSTEM, REV, REC].contains(&k), 10)
}
#[inline(never)]
fn auth(a: &A, d: &[u8], q: &A) -> ProgramResult {
    signed(a)?;
    system(a)?;
    party(*a.address())?;
    if d[83] == 0 {
        return check(a.address().is_on_curve(), 10);
    }
    check(q.owner() == SQUADS && !q.executable(), 10)?;
    let v = q.try_borrow()?;
    check(
        v.len() >= 100 && num(&v, 0) == 0xec4fa144ba7974e0 && v[94] <= 1,
        10,
    )?;
    let i = 95 + 32 * v[94] as usize;
    check(v.len() >= i + 5, 10)?;
    let count = u32::from_le_bytes(v[i + 1..i + 5].try_into().unwrap()) as usize;
    let threshold = u16::from_le_bytes([v[72], v[73]]) as usize;
    check(
        threshold > 0 && threshold <= count && count <= (v.len() - i - 5) / 33,
        10,
    )?;
    let (m, b) = derive(&[b"multisig", b"multisig", &v[8..40]], &SQUADS)?;
    check(
        q.address() == &m
            && v[i] == b
            && a.address() == &derive(&[b"multisig", m.as_ref(), b"vault", &d[84..]], &SQUADS)?.0,
        10,
    )
}
fn mint(m: &A, t: &A) -> ProgramResult {
    target(t, TOKEN)?;
    check(
        m.owner() == TOKEN && m.address() == &MINT && !m.executable(),
        9,
    )?;
    let x = m.try_borrow()?;
    check(
        x.len() == 82 && x[44..46] == [6, 1] && numtag(&x, 0) && numtag(&x, 46),
        9,
    )
}
fn numtag(v: &[u8], i: usize) -> bool {
    v[i..i + 4] == [0; 4] || v[i..i + 4] == [1, 0, 0, 0]
}
#[derive(PartialEq, Clone, Copy)]
enum Role {
    Party,
    Custody,
    Wrong,
}
fn token(a: &A, k: &K, r: Role) -> R<u64> {
    dest(a, ata(k)?)?;
    check(a.owner() == TOKEN, 9)?;
    let v = a.try_borrow()?;
    check(
        v.len() == 165
            && key(&v, 0) == MINT
            && v[108] == 1
            && v[109..113] == [0; 4]
            && numtag(&v, 72)
            && numtag(&v, 129)
            && (key(&v, 32) == *k) == (r != Role::Wrong),
        9,
    )?;
    if r == Role::Custody {
        check(v[72] == 0 && num(&v, 121) == 0 && v[129] == 0, 9)?
    }
    Ok(num(&v, 64))
}
#[inline(never)]
fn sys(from: &A, to: &A, x: u64) -> ProgramResult {
    if x == 0 {
        return Ok(());
    }
    let mut d = [0; 12];
    d[0] = 2;
    put(&mut d, 4, x);
    invoke_signed(
        &InstructionView {
            program_id: &SYSTEM,
            accounts: &[
                InstructionAccount::writable_signer(from.address()),
                InstructionAccount::writable(to.address()),
            ],
            data: &d,
        },
        &[from, to],
        &[],
    )
}
#[inline(never)]
fn init(l: &A, p: &K, s: &[Signer]) -> ProgramResult {
    let metas = [InstructionAccount::writable_signer(l.address())];
    let mut d = [0; 36];
    d[0] = 8;
    put(&mut d, 4, LEN as u64);
    invoke_signed(
        &InstructionView {
            program_id: &SYSTEM,
            accounts: &metas,
            data: &d[..12],
        },
        &[l],
        s,
    )?;
    d[0] = 1;
    d[4..].copy_from_slice(p.as_ref());
    invoke_signed(
        &InstructionView {
            program_id: &SYSTEM,
            accounts: &metas,
            data: &d,
        },
        &[l],
        s,
    )
}
#[inline(never)]
fn transfer(f: &A, t: &A, m: &A, owner: &A, x: u64, s: &[Signer]) -> ProgramResult {
    let mut d = [0; 10];
    d[0] = 12;
    put(&mut d, 1, x);
    d[9] = 6;
    invoke_signed(
        &InstructionView {
            program_id: &TOKEN,
            accounts: &[
                InstructionAccount::writable(f.address()),
                InstructionAccount::readonly(m.address()),
                InstructionAccount::writable(t.address()),
                InstructionAccount::readonly_signer(owner.address()),
            ],
            data: &d,
        },
        &[f, m, t, owner],
        s,
    )
}
fn debit(a: &mut [A], to: usize, x: u64) -> ProgramResult {
    let left = sub(a[0].lamports(), x)?;
    let right = add(a[to].lamports(), x)?;
    a[0].set_lamports(left);
    a[to].set_lamports(right);
    Ok(())
}
#[inline(never)]
fn close(t: &A, l: &A, o: &A, s: &[Signer]) -> ProgramResult {
    invoke_signed(
        &InstructionView {
            program_id: &TOKEN,
            accounts: &[
                InstructionAccount::writable(t.address()),
                InstructionAccount::writable(l.address()),
                InstructionAccount::readonly_signer(o.address()),
            ],
            data: &[9],
        },
        &[t, l, o],
        s,
    )
}
struct State([u8; LEN]);
impl State {
    fn terms(&mut self, d: &[u8]) {
        self.0[80..88].copy_from_slice(&d[1..9]);
        self.0[10..12].copy_from_slice(&d[9..11]);
        self.0[88..128].copy_from_slice(&d[11..51]);
        self.0[160..192].copy_from_slice(&d[51..83]);
    }
    fn validate(&self, len: usize) -> ProgramResult {
        let v = &self.0;
        let phase = v[9];
        let b = key(v, 16);
        let n = key(v, 48);
        party(b)?;
        check(
            v[10] < 2 && v[11] < 2 && v[12..16] == [0; 4] && phase <= 5,
            5,
        )?;
        if matches!(phase, 1 | 4 | 5) {
            party(n)?;
            check(n != b, 10)?
        } else {
            check(n == SYSTEM, 5)?
        }
        if phase >= 2 {
            return check(
                len == END
                    && &v[..8] == b"SOLOEND1"
                    && (num(v, 136) == 0 || (phase == 4 && v[10] == 1)),
                5,
            );
        }
        check(len == LEN && &v[..8] == b"SOLOLOAN" && num(v, 152) == 0, 5)?;
        fee(num(v, 88))?;
        check(
            num(v, 96) > 0 && num(v, 104) > 0 && num(v, 120) as i64 > 0,
            6,
        )?;
        let allowed = key(v, 160);
        if allowed != SYSTEM {
            party(allowed)?;
            check(allowed != b && (phase == 0 || allowed == n), 10)?
        }
        let t = num(v, 128) as i64;
        if phase == 0 {
            check(t == 0 && num(v, 136) == 0, 5)
        } else {
            check(
                t < (num(v, 112) as i64) && maturity(t, num(v, 120) as i64)? == num(v, 136) as i64,
                5,
            )
        }
    }
    fn save(&self, l: &mut A) -> ProgramResult {
        let len = if self.0[9] < 2 { LEN } else { END };
        if l.data_len() != len {
            l.resize(len)?
        }
        l.try_borrow_mut()?.copy_from_slice(&self.0[..len]);
        Ok(())
    }
}
fn reserve(n: usize) -> R<u64> {
    Rent::get()?.try_minimum_balance(n)
}
// Only borrower sponsorship and self-repayment may alias. Each remapped
// token account is still independently derived from its expected owner.
fn check_accounts(a: &[A], count: usize, op: u8, both: bool) -> ProgramResult {
    check(a.len() == count, 2)?;
    for (i, x) in a.iter().enumerate() {
        for (j, y) in a[..i].iter().enumerate() {
            if x.address() == y.address() {
                check(
                    matches!((op, j, i), (0, 1, 2) | (4, 1, 3))
                        || (op == 4 && both && j == 5 && i == count - 3),
                    2,
                )?
            }
        }
    }
    Ok(())
}
#[inline(never)]
pub fn process_instruction(p: &K, a: &mut [A], d: &[u8]) -> ProgramResult {
    let op = decode(d)?;
    check(a.len() >= 2, 2)?;
    writable(&a[0])?;
    let mut st = State([0; LEN]);
    let len = if op == 0 {
        check(a.len() >= 4, 2)?;
        system(&a[0])?;
        st.terms(d);
        st.0[..8].copy_from_slice(b"SOLOLOAN");
        st.0[16..48].copy_from_slice(a[1].address().as_ref());
        st.0[192..].copy_from_slice(a[2].address().as_ref());
        LEN
    } else {
        check(a[0].owner() == *p, 5)?;
        let v = a[0].try_borrow()?;
        check(matches!(v.len(), LEN | END), 5)?;
        st.0[..v.len()].copy_from_slice(&v);
        v.len()
    };
    st.validate(len)?;
    // Both layouts retain the signer that funded storage. Neither the System
    // Program nor the loan PDA can have been this distinct signer.
    let payer = key(&st.0, if len == END { 96 } else { 192 });
    check(payer != SYSTEM && payer != *a[0].address(), 5)?;
    let b = key(&st.0, 16);
    let id = num(&st.0, 80).to_le_bytes();
    let (l, bump) = loan(p, &b, num(&st.0, 80))?;
    check(a[0].address() == &l && (op == 0 || st.0[8] == bump), 4)?;
    st.0[8] = bump;
    let bb = [bump];
    let seeds = [
        Seed::from(b"solo-loan"),
        Seed::from(b.as_ref()),
        Seed::from(&id),
        Seed::from(&bb),
    ];
    let signs = [Signer::from(&seeds)];
    let v = &st.0;
    let live = v[9] < 2;
    let c = if live { num(v, 96) } else { 0 };
    let protected = add(
        reserve(len)?,
        if live {
            if v[11] == 0 {
                c
            } else {
                0
            }
        } else {
            num(v, 128)
        },
    )?;
    if op != 0 {
        sub(a[0].lamports(), protected)?;
    }
    let now = Clock::get()?.unix_timestamp;
    match op {
        0 | 3 => enter(p, a, d, &mut st, now, &signs),
        1 | 2 | 4 | 5 => exit(p, a, d, &mut st, now, &signs),
        _ => maintenance(p, a, d, &mut st, protected, &signs),
    }
}
#[inline(never)]
fn enter(p: &K, a: &mut [A], d: &[u8], st: &mut State, now: i64, s: &[Signer]) -> ProgramResult {
    let v = &mut st.0;
    let create = d[0] == 0;
    check(v[9] == 0 && now < (num(v, 112) as i64), 7)?;
    let spl = v[if create { 11 } else { 10 }] == 1;
    let base = if create { 4 } else { 5 };
    let end = if spl { base * 2 } else { base };
    check_accounts(a, end + d[83] as usize, d[0], false)?;
    auth(&a[1], d, &a[a.len() - 1])?;
    target(&a[base - 1], SYSTEM)?;
    let x = num(v, if create { 96 } else { 88 });
    // Only accumulate amounts debited from the same source and asset.
    let mut extra = 0;
    if create {
        signed(&a[2])?;
        system(&a[2])?;
        let cost = reserve(LEN)?.saturating_sub(a[0].lamports());
        sub(a[2].lamports(), cost)?;
        put(v, 144, cost);
        if a[1].address() == a[2].address() {
            extra = cost
        }
    } else {
        check(
            d[1..9] == v[80..88]
                && d[9..11] == v[10..12]
                && d[11..51] == v[88..128]
                && d[51..83] == v[160..192],
            6,
        )?;
        dest(&a[2], key(v, 16))?;
        dest(&a[3], REV)?;
        extra = fee(x)?;
        v[48..80].copy_from_slice(a[1].address().as_ref());
        v[9] = 1;
        put(v, 128, now as u64);
        let m = maturity(now, num(v, 120) as i64)?;
        put(v, 136, m as u64);
        st.validate(LEN)?;
    }
    let to = if create { 0 } else { 2 };
    if spl {
        mint(&a[end - 2], &a[end - 1])?;
        sub(
            token(&a[base], a[1].address(), Role::Party)?,
            add(x, if create { 0 } else { extra })?,
        )?;
        add(
            token(
                &a[base + 1],
                a[to].address(),
                if create { Role::Custody } else { Role::Party },
            )?,
            x,
        )?;
        if !create {
            add(token(&a[7], &REV, Role::Party)?, extra)?;
        }
    } else {
        sub(a[1].lamports(), add(x, extra)?)?;
        add(
            if create {
                a[0].lamports().max(reserve(LEN)?)
            } else {
                a[2].lamports()
            },
            x,
        )?;
        if !create {
            add(a[3].lamports(), extra)?;
        }
    }
    if create {
        sys(&a[2], &a[0], num(&st.0, 144))?;
        init(&a[0], p, s)?;
    }
    if spl {
        transfer(&a[base], &a[base + 1], &a[end - 2], &a[1], x, &[])?;
        if !create {
            transfer(&a[5], &a[7], &a[8], &a[1], extra, &[])?;
        }
    } else {
        sys(&a[1], &a[to], x)?;
        if !create {
            sys(&a[1], &a[3], extra)?;
        }
    }
    st.save(&mut a[0])
}
#[inline(never)]
fn exit(p: &K, a: &mut [A], d: &[u8], st: &mut State, now: i64, s: &[Signer]) -> ProgramResult {
    let op = d[0];
    let repay = op == 4;
    let v = &mut st.0;
    let b = key(v, 16);
    let n = key(v, 48);
    let c = num(v, 96);
    let r = num(v, 104);
    let deadline = num(v, if op <= 2 { 112 } else { 136 }) as i64;
    check(
        v[9] == u8::from(op >= 4) && (now < deadline) == matches!(op, 1 | 4),
        7,
    )?;
    let pt = repay && v[10] == 1;
    let ct = v[11] == 1;
    let fallback = repay && d[1] == 1;
    check(!fallback || pt, 1)?;
    // First collateral account follows any payment and fallback legs.
    let i = if repay {
        5 + 2 * (pt as usize + fallback as usize)
    } else {
        2
    };
    let m = i + 2 * ct as usize;
    check_accounts(a, m + 2 * (pt || ct) as usize, op, pt && ct)?;
    if pt || ct {
        mint(&a[m], &a[m + 1])?
    }
    let to = if repay { 3 } else { 1 };
    let recipient = if op == 5 { n } else { b };
    dest(&a[to], recipient)?;
    if op == 1 {
        signed(&a[1])?
    }
    if ct {
        sub(token(&a[i], a[0].address(), Role::Custody)?, c)?;
        add(token(&a[i + 1], &recipient, Role::Party)?, c)?;
    } else {
        add(a[to].lamports(), c)?;
    }
    let refund = reserve(LEN)?.saturating_sub(reserve(END)?).min(num(v, 144));
    if repay {
        signed(&a[1])?;
        dest(&a[2], n)?;
        target(&a[4], SYSTEM)?;
        if pt {
            sub(token(&a[5], a[1].address(), Role::Party)?, r)?;
            if fallback {
                token(&a[6], &n, Role::Wrong)?;
                let h = hold(p, a[0].address())?.0;
                check(a[7].address() == &h, 4)?;
                add(token(&a[8], &h, Role::Custody)?, r)?;
            } else {
                add(token(&a[6], &n, Role::Party)?, r)?;
            }
            transfer(
                &a[5],
                &a[if fallback { 8 } else { 6 }],
                &a[m],
                &a[1],
                r,
                &[],
            )?;
        } else {
            system(&a[1])?;
            sub(a[1].lamports(), r)?;
            add(a[2].lamports(), r)?;
            sys(&a[1], &a[2], r)?;
        }
    }
    if ct {
        transfer(&a[i], &a[i + 1], &a[m], &a[0], c, s)?
    } else {
        debit(a, to, c)?
    }
    v[..8].copy_from_slice(b"SOLOEND1");
    v[9] = if op < 3 { op + 1 } else { op };
    put(v, 88, now as u64);
    v.copy_within(192..224, 96);
    put(v, 128, refund);
    put(v, 136, if fallback { r } else { 0 });
    st.save(&mut a[0])
}
#[inline(never)]
fn maintenance(
    p: &K,
    a: &mut [A],
    d: &[u8],
    st: &mut State,
    protected: u64,
    s: &[Signer],
) -> ProgramResult {
    let v = &mut st.0;
    let op = d[0];
    let live = v[9] < 2;
    let f = key(v, if live { 192 } else { 96 });
    if op == 7 || d == [6, 0] {
        check_accounts(a, 2, op, false)?;
        let x = if op == 7 {
            check(!live, 7)?;
            dest(&a[1], f)?;
            num(v, 128)
        } else {
            dest(&a[1], REC)?;
            sub(a[0].lamports(), protected)?
        };
        check(x > 0, 11)?;
        debit(a, 1, x)?;
        if op == 7 {
            put(v, 128, 0);
            st.save(&mut a[0])?
        }
        return Ok(());
    }
    let h = op == 9 || d[1] == 2;
    let i = 1 + h as usize + (op == 8) as usize;
    check_accounts(a, i + if op == 8 { 2 } else { 4 }, op, false)?;
    let (hk, hb) = hold(p, a[0].address())?;
    let bb = [hb];
    let l = *a[0].address();
    let hs = [
        Seed::from(b"repayment"),
        Seed::from(l.as_ref()),
        Seed::from(&bb),
    ];
    let sig = [Signer::from(&hs)];
    let (o, sign) = if h {
        check(a[i - 1].address() == &hk, 4)?;
        (i - 1, &sig[..])
    } else {
        (0, s)
    };
    let locked = if h {
        if live {
            0
        } else {
            num(v, 136)
        }
    } else if live && v[11] == 1 {
        num(v, 96)
    } else {
        0
    };
    let bal = token(&a[i], a[o].address(), Role::Custody)?;
    if op == 8 {
        dest(&a[1], f)?;
        target(&a[i + 1], TOKEN)?;
        check(locked == 0 && bal == 0, 11)?;
        let proceeds = a[i].lamports();
        let x = proceeds.min(reserve(165)?);
        add(a[0].lamports(), proceeds)?;
        add(a[1].lamports(), x)?;
        close(&a[i], &a[0], &a[o], sign)?;
        return debit(a, 1, x);
    }
    mint(&a[i + 2], &a[i + 3])?;
    let excess = sub(bal, locked)?;
    let (to, x) = if op == 9 {
        check(v[9] == 4, 7)?;
        (key(v, 48), locked)
    } else {
        (REC, excess)
    };
    check(x > 0, 11)?;
    add(token(&a[i + 1], &to, Role::Party)?, x)?;
    transfer(&a[i], &a[i + 1], &a[i + 2], &a[o], x, sign)?;
    if op == 9 {
        put(v, 136, 0);
        st.save(&mut a[0])?
    }
    Ok(())
}
