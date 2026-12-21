pub const PROGRAM: solana_address::Address = solana_address::Address::new_from_array([77; 32]);
use solana_address::Address as K;
use solana_instruction::{AccountMeta as M, Instruction as I};
use solo_loan::*;
pub fn w(k: K) -> M {
    M::new(k, false)
}
pub fn s(k: K) -> M {
    M::new(k, true)
}
pub fn ro(k: K) -> M {
    M::new_readonly(k, false)
}
pub fn at(k: K) -> K {
    ata(&k).unwrap()
}
pub fn ix(program_id: K, accounts: Vec<M>, data: Vec<u8>) -> I {
    I {
        program_id,
        accounts,
        data,
    }
}
pub fn prepare(f: K, k: K) -> I {
    ix(
        ATA,
        vec![s(f), w(at(k)), ro(k), ro(MINT), ro(SYSTEM), ro(TOKEN)],
        vec![1],
    )
}
pub fn mint_to(f: K, k: K, x: u64) -> I {
    let mut d = vec![7];
    d.extend(x.to_le_bytes());
    ix(TOKEN, vec![w(MINT), w(at(k)), s(f)], d)
}
pub fn change(k: K, from: K, to: K) -> I {
    let mut d = vec![6, 2, 1];
    d.extend(to.as_ref());
    ix(TOKEN, vec![w(at(k)), s(from)], d)
}
pub const P: u64 = 10_000_001;
pub const C: u64 = 20_000_000;
pub const R: u64 = 9_000_000;
#[derive(Clone, Copy)]
pub struct Deal {
    pub b: K,
    pub n: K,
    pub f: K,
    pub id: u64,
    pub pt: bool,
    pub ct: bool,
    pub deadline: i64,
    pub duration: i64,
    pub allowed: K,
}
impl Deal {
    pub fn l(&self) -> K {
        loan(&PROGRAM, &self.b, self.id).unwrap().0
    }
    pub fn h(&self) -> K {
        hold(&PROGRAM, &self.l()).unwrap().0
    }
    pub fn call(&self, op: u8, param: u8, payer: K) -> I {
        let Self {
            b,
            n,
            f,
            id,
            pt,
            ct,
            deadline,
            duration,
            allowed,
        } = *self;
        let l = self.l();
        let h = self.h();
        let mut a = vec![w(l)];
        let mut d = vec![op];
        if op == 0 || op == 3 {
            d.extend(id.to_le_bytes());
            d.extend([pt as u8, ct as u8]);
            for x in [P, C, R, deadline as u64, duration as u64] {
                d.extend(x.to_le_bytes())
            }
            d.extend(allowed.as_ref());
            d.extend([0, 0]);
        }
        if matches!(op, 4 | 6 | 8) {
            d.push(param)
        }
        let u = [ro(MINT), ro(TOKEN)];
        match op {
            0 => {
                a.extend([s(b), s(f), ro(SYSTEM)]);
                if ct {
                    a.extend([w(at(b)), w(at(l))]);
                    a.extend(u)
                }
            }
            1 | 2 | 5 => {
                let k = if op == 5 { n } else { b };
                a.push(if op == 1 { s(b) } else { w(k) });
                if ct {
                    a.extend([w(at(l)), w(at(k))]);
                    a.extend(u)
                }
            }
            3 => {
                a.extend([s(n), w(b), w(REV), ro(SYSTEM)]);
                if pt {
                    a.extend([w(at(n)), w(at(b)), w(at(REV))]);
                    a.extend(u)
                }
            }
            4 => {
                a.extend([s(payer), w(n), w(b), ro(SYSTEM)]);
                if pt {
                    a.extend([w(at(payer)), w(at(n))]);
                    if param == 1 {
                        a.extend([ro(h), w(at(h))])
                    }
                }
                if ct {
                    a.extend([w(at(l)), w(at(b))])
                }
                if pt || ct {
                    a.extend(u)
                }
            }
            6 if param == 0 => a.push(w(REC)),
            6 | 8 | 9 => {
                if op == 8 {
                    a.push(w(f))
                }
                let k = if op == 9 || param == 2 {
                    a.push(ro(h));
                    h
                } else {
                    l
                };
                a.push(w(at(k)));
                if op == 8 {
                    a.push(ro(TOKEN))
                } else {
                    a.push(w(at(if op == 9 { n } else { REC })));
                    a.extend(u)
                }
            }
            7 => a.push(w(f)),
            _ => panic!(),
        }
        ix(PROGRAM, a, d)
    }
}
