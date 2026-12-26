#!/usr/bin/env python3
"""Do the proofs notice mistakes? Plants one mistake at a time in a COPY of logic.rs or actions.rs, translates it, builds the proofs and says what fails first.
The file about the changed function is built as early as its imports allow; after the first failure the other files are skipped.
Files that do not name any changed definition are taken from the unchanged build. If nothing fails, everything is built once more without that shortcut.

Usage: mutate.py PROGRAM_FOLDER [--out FOLDER] [--list] [WORD ...]
  WORD    only mistakes whose name or sentence contains one of the words; or numbers of the list, like 7 or 20-35
  --out   where the copies, logs and results go (default: a temporary folder; it is kept)
One process at a time. The real files are only read. Exit 0 if every mistake was noticed and every harmless change is as expected.

Each mistake has a kind:
  lock   the program refuses too much, or funds stay behind
  theft  the wrong person, a wrong amount, a missing permission
  rule   another difference to the design
  same   NOT a mistake: the program still does the same. Such a change may break a proof too, because a proof follows the text of the program. It shows
         that a failing proof alone does not prove a bug.
"""
import glob, os, re, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
CORE = ['Core/Types', 'Core/Funs']
SPEC = ['Model', 'Lemmas', 'Theorems']                      # do not depend on the Rust: built once

# Every mistake leaves all functions and constants in use: else the translation loses one, and the proof fails only because a name is gone.
# (kind, place, old text, new text, what goes wrong). The place is `file.function`, or `file` for a constant. The old text must be there exactly once.
M = []
def m(kind, place, old, new, why): M.append((kind, place, old, new, why))

# ---------------------------------------------------------------- logic.rs: the bytes
m('theft', 'logic', 'DEFAULTED: u8 = 4', 'DEFAULTED: u8 = 3', 'repaid and defaulted are the same number')
m('rule', 'logic', 'OPEN: u8 = 1', 'OPEN: u8 = 0', 'an account full of zeros is an open offer')
m('rule', 'logic', 'ENDED_AT: usize = 39', 'ENDED_AT: usize = 31', 'the end overwrites the deadline')
m('theft', 'logic', 'ENDED_AT: usize = 39', 'ENDED_AT: usize = 40', 'the end overwrites the first byte of the borrower')
m('theft', 'logic', 'SOL_OWED: usize = 120', 'SOL_OWED: usize = 119', 'the SOL owed overwrites the bump')
m('lock', 'logic', 'SOL_OWED: usize = 120', 'SOL_OWED: usize = 121', 'the SOL owed overwrites the mark of the USDC')
m('theft', 'logic', 'REPAYMENT: usize = 19', 'REPAYMENT: usize = 11', 'the repayment is read from the collateral')
m('lock', 'logic.num', 'while j < n', 'while j + 1 < n', 'the top byte of a number is not read')
m('rule', 'logic.num', '<< (8 * j)', '<< (8 * (n - 1 - j))', 'numbers are read with the wrong end first')
m('lock', 'logic.put', 'while j < 8', 'while j < 7', 'the top byte of a number is not written')
m('lock', 'logic.key', 'while j < 32', 'while j < 31', 'the last byte of an address is lost')
m('lock', 'logic.copy', 'while j < n', 'while j + 1 < n', 'the last byte is not copied')
m('theft', 'logic.same', 'while j < n', 'while j + 1 < n', 'the last byte is not compared')
m('theft', 'logic.same', 'return false', 'return true', 'different bytes count as equal')
m('lock', 'logic.same', '!= v', '== v', 'equal bytes count as different')

m('rule', 'logic', 'EARLY: Error = Error(107)', 'EARLY: Error = Error(105)', 'too early has the number of a wrong phase')
m('rule', 'logic.claim', 'Err(Error::EARLY)', 'Err(if now == 0 { Error::EARLY } else { Error::PHASE })', 'too early is reported as a wrong phase')

# the call data
m('rule', 'logic.length', 'CREATE => 39', 'CREATE => 40', 'create wants one byte more')
m('lock', 'logic.length', 'CANCEL | CLAIM | REFUND => 1', 'CANCEL | CLAIM => 1', 'there is no refund')
m('lock', 'logic.length', 'CANCEL | CLAIM | REFUND => 1', 'CANCEL | REFUND => 1', 'there is no claim')
m('lock', 'logic.length', 'CANCEL | CLAIM | REFUND => 1', 'CLAIM | REFUND => 1', 'there is no cancel')
m('lock', 'logic.length', 'REPAY => 63', 'REPAY => 64', 'repay wants one byte more')
m('rule', 'logic.decode', 'd.len() != length(action)', 'd.len() < length(action)', 'longer call data pass')
m('rule', 'logic.decode', 'd[9] > 1 || ', '', 'create does not check the side')
m('rule', 'logic.decode', ' || d[10] > 1', '', 'create does not check the kind')
m('rule', 'logic.decode', '(d[9] > 1 || d[10] > 1)', '(d[9] > 1 && d[10] > 1)', 'a wrong side or kind alone passes')
m('rule', 'logic.decode', 'd[9] > 1', 'd[9] > 0', 'a lender cannot make an offer')
m('rule', 'logic.decode', 'd[10] > 1', 'd[10] > 2', 'kind 2 passes')
m('lock', 'logic.decode', 'd[1] > 1', 'd[1] > 0', 'the USDC can never be paid out')
m('rule', 'logic.decode', 'd[1] > 1', 'd[1] > 2', 'a payout of coin 2 passes')

# arithmetic
m('theft', 'logic.add', 'Ok(z)', 'Ok(x)', 'a sum forgets the second number')
m('theft', 'logic.sub', 'Ok(z)', 'Ok(x)', 'a difference forgets the second number')
m('theft', 'logic.fee', 'p / 100 +', 'p / 50 +', 'the fee is 2%')
m('rule', 'logic.fee', '{ 0 } else { 1 }', '{ 0 } else { 0 }', 'the fee is rounded down')
m('rule', 'logic.fee', '{ 0 } else { 1 }', '{ 1 } else { 1 }', 'the fee is one too high for full hundreds')
m('rule', 'logic.fee', 'p % 100 == 0', 'p % 10 == 0', 'the fee is rounded down for full tens')
m('theft', 'logic.other', 'x == 0', 'x == 1', 'the other side is the same side')
m('theft', 'logic.party', 'side == 0', 'side == 1', 'borrower and lender are exchanged')
m('theft', 'logic.maker', 'party(st[SIDE])', 'party(other(st[SIDE]))', 'the taker counts as the maker')
m('theft', 'logic.maker', 'party(st[SIDE])', 'BORROWER', 'the borrower counts as the maker')

# ---------------------------------------------------------------- logic.rs: the rules
m('theft', 'logic.stake', 'coin: other(st[KIND])', 'coin: st[KIND]', 'the borrower brings the wrong coin')
m('theft', 'logic.stake', 'COLLATERAL', 'PRINCIPAL', 'the borrower brings the principal, not the collateral')
m('theft', 'logic.stake', 'amount: total', 'amount: p', 'the lender does not bring the fee')
m('theft', 'logic.stake', 'side == 0', 'side == 1', 'each side brings what the other owes')
m('rule', 'logic.stake', 'let total = add(p, fee(p))?;\n    if side == 0 {', 'let total = if side == 0 { 0 } else { add(p, fee(p))? };\n    if side == 0 {',
  'a borrower can offer a principal that no lender can bring')

m('lock', 'logic.create', 'st[PHASE] = OPEN;', 'st[PHASE] = ACTIVE;', 'a new offer counts as a running loan')
m('lock', 'logic.create', 'st[PHASE] = OPEN;', '', 'a new offer has no phase')
m('theft', 'logic.create', 'copy(st, TERMS, d, 9, 30)', 'copy(st, TERMS, d, 9, 29)', 'the top byte of the time is not saved')
m('theft', 'logic.create', 'copy(st, TERMS, d, 9, 30)', 'copy(st, TERMS, d, 8, 30)', 'the terms are read from the wrong place')
m('lock', 'logic.create', 'copy(st, BORROWER, signer, 0, 32);', '', 'the borrower is not saved')
m('lock', 'logic.create', 'copy(st, LENDER, signer, 0, 32);', '', 'the lender is not saved (a cancelled loan pays him too)')
m('lock', 'logic.create', 'copy(st, ID, d, 1, 8)', 'copy(st, ID, d, 1, 0)', 'the id is not saved: the loan cannot sign')
m('lock', 'logic.create', 'copy(st, ID, d, 1, 8)', 'copy(st, ID, d, 1, 7)', 'the top byte of the id is not saved')
m('lock', 'logic.create', 'st[BUMP] = bump;', 'st[BUMP] = 0;', 'the bump is not saved: the loan cannot sign')
m('lock', 'logic.create', 'st[BUMP] = bump;', 'st[BUMP] = 255;', 'the wrong bump is saved, often the right one')
m('lock', 'logic.create', 'st[BUMP] = bump;', 'st[BUMP] = bump ^ 1;', 'the wrong bump is saved')
m('lock', 'logic.create', 'put(st, SOL_OWED, stake.amount);', '', 'the SOL of the maker is not written down')
m('lock', 'logic.create', 'stake.coin == SOL', 'stake.coin == USDC', 'USDC is written down as SOL')
m('theft', 'logic.create', 'put(st, SOL_OWED, stake.amount)', 'put(st, SOL_OWED, num(st, COLLATERAL, 8))', 'the wrong amount is written down for a lender')
m('theft', 'logic.create', 'let side = st[SIDE];', 'let side = other(st[SIDE]);', 'the maker brings what the taker owes')
m('rule', 'logic.create', 'let side = st[SIDE];', 'let side = st[SIDE];\n    if num(st, PRINCIPAL, 8) == 0 {\n        return Err(Error::AMOUNT);\n    }', 'an offer with principal zero is refused')

m('theft', 'logic.accept', 'if st[PHASE] != OPEN {', 'if st[PHASE] == 0 {', 'any loan can be accepted again')
m('rule', 'logic.accept', 'st[PHASE] != OPEN', 'st[PHASE] != ACTIVE', 'an open offer cannot be accepted')
m('theft', 'logic.accept', 'if !same(st, TERMS, d, 1, 30) {\n        return Err(Error::TERMS);\n    }', '', 'the taker may sign other terms')
m('theft', 'logic.accept', 'same(st, TERMS, d, 1, 30)', 'same(st, TERMS, d, 1, 26)', 'the time is not compared with the signed terms')
m('theft', 'logic.accept', 'same(st, TERMS, d, 1, 30)', 'same(st, PRINCIPAL, d, 3, 28)', 'side and kind are not compared with the signed terms')
m('theft', 'logic.accept', 'let side = other(st[SIDE]);', 'let side = st[SIDE];', 'the taker replaces the maker')
m('lock', 'logic.accept', 'copy(st, party(side), signer, 0, 32);', '', 'the taker is not saved')
m('lock', 'logic.accept', 'copy(st, party(side), signer, 0, 32)', 'copy(st, LENDER, signer, 0, 32)', 'the taker is always saved as the lender')
m('theft', 'logic.accept', 'num(st, DURATION, 4)', 'num(st, DURATION, 0)', 'the deadline is now')
m('theft', 'logic.accept', 'num(st, DURATION, 4)', 'num(st, DURATION, 3)', 'the top byte of the time does not count')
m('same', 'logic.accept', 'num(st, DURATION, 4)', 'num(st, DURATION, 5)', 'the next byte belongs to the deadline, which is zero before the accept')
m('theft', 'logic.accept', 'put(st, DEADLINE, deadline as u64);', '', 'the deadline is not saved: the lender can claim at once')
m('lock', 'logic.accept', 'put(st, DEADLINE, deadline as u64)', 'put(st, ENDED_AT, deadline as u64)', 'the deadline is saved in the wrong place')
m('rule', 'logic.accept', 'None => return Err(Error::AMOUNT)', 'None => i64::MAX', 'a deadline that is too large becomes the largest one')
m('theft', 'logic.accept', 'st[KIND] == SOL', 'st[KIND] == USDC', 'the collateral is written down for the wrong coin')
m('lock', 'logic.accept', 'let owed = if st[KIND] == SOL {\n        0', 'let owed = if st[KIND] == SOL {\n        num(st, PRINCIPAL, 8)', 'the principal still counts as owed after it left')
m('lock', 'logic.accept', 'num(st, COLLATERAL, 8)\n    };', '0\n    };', 'the collateral in SOL is forgotten')
m('theft', 'logic.accept', 'num(st, COLLATERAL, 8)\n    };', 'num(st, PRINCIPAL, 8)\n    };', 'the principal is written down, not the collateral')
m('lock', 'logic.accept', 'put(st, SOL_OWED, owed);', '', 'the SOL owed of the offer stays (a lender who lent SOL still seems to be owed it)')
m('theft', 'logic.accept', 'st[PHASE] = ACTIVE;', '', 'an accepted offer stays open: it can be cancelled or accepted again')
m('theft', 'logic.accept', 'stake(st, side)', 'stake(st, st[SIDE])', 'the taker brings what the maker brought')
m('rule', 'logic.accept', 'let side = other(st[SIDE]);', 'if num(st, DURATION, 4) < 60 {\n        return Err(Error::TERMS);\n    }\n    let side = other(st[SIDE]);', 'a short loan cannot be accepted')
m('rule', 'logic.accept', 'let side = other(st[SIDE]);', 'if same(st, maker(st), signer, 0, 32) {\n        return Err(Error::ACCOUNT);\n    }\n    let side = other(st[SIDE]);', 'the maker cannot accept his own offer')

m('theft', 'logic.repay', 'if st[PHASE] != ACTIVE {', 'if st[PHASE] == 0 {', 'any loan can be repaid, also after a default')
m('theft', 'logic.repay', 'if st[PHASE] != ACTIVE {', 'if st[PHASE] != ACTIVE && st[PHASE] != DEFAULTED {', 'a loan can be repaid after the claim')
m('lock', 'logic.repay', 'st[PHASE] != ACTIVE', 'st[PHASE] != OPEN', 'a running loan cannot be repaid')
m('rule', 'logic.repay', '!same(st, TERMS, d, 1, 30) || ', '', 'the payer may sign other terms')
m('rule', 'logic.repay', ' || !same(st, BORROWER, d, 31, 32)', '', 'the payer may name another borrower')
m('rule', 'logic.repay', '30) || !same', '30) && !same', 'only one of terms and borrower must be right')
m('lock', 'logic.repay', 'same(st, BORROWER, d, 31, 32)', 'same(st, LENDER, d, 31, 32)', 'the payer must name the lender')
m('lock', 'logic.repay', 'let coin = st[KIND];', 'if now > num(st, DEADLINE, 8) as i64 {\n        return Err(Error::EARLY);\n    }\n    let coin = st[KIND];', 'no repayment after the deadline')
m('lock', 'logic.repay', 'let coin = st[KIND];', 'if now >= num(st, DEADLINE, 8) as i64 {\n        return Err(Error::EARLY);\n    }\n    let coin = st[KIND];', 'no repayment in the second of the deadline')
m('lock', 'logic.repay', 'let coin = st[KIND];', 'if num(st, REPAYMENT, 8) == 0 {\n        return Err(Error::AMOUNT);\n    }\n    let coin = st[KIND];', 'a repayment of zero is refused')
m('theft', 'logic.repay', 'let coin = st[KIND];', 'let coin = other(st[KIND]);', 'the repayment is in the wrong coin')
m('theft', 'logic.repay', 'num(st, REPAYMENT, 8)', 'if coin == SOL { num(st, REPAYMENT, 8) } else { num(st, PRINCIPAL, 8) }', 'for USDC only the principal is repaid')
m('lock', 'logic.repay', 'put(st, SOL_OWED, amount);', '', 'a repayment in SOL is not written down')
m('lock', 'logic.repay', 'if coin == SOL {\n        put(st, SOL_OWED, amount);\n    }', 'put(st, SOL_OWED, amount);', 'a repayment in USDC is written down as SOL')
m('theft', 'logic.repay', 'finish(st, REPAID, now)', 'finish(st, DEFAULTED, now)', 'a repaid loan counts as defaulted')
m('theft', 'logic.repay', 'finish(st, REPAID, now);', '', 'a repaid loan is still running: the lender can claim too')

m('theft', 'logic.cancel', 'if st[PHASE] != OPEN {', 'if st[PHASE] == 0 {', 'a running loan can be cancelled')
m('rule', 'logic.cancel', 'if st[PHASE] != OPEN {', 'if st[PHASE] != OPEN && st[PHASE] != CANCELLED {', 'an offer can be cancelled twice')
m('theft', 'logic.cancel', 'if !same(st, maker, signer, 0, 32) {\n        return Err(Error::ACCOUNT);\n    }', '', 'anybody can cancel')
m('same', 'logic.cancel', 'let maker = maker(st);', 'let maker = LENDER;', 'while the offer is open both keys are the maker')
m('lock', 'logic.cancel', 'finish(st, CANCELLED, now);', 'finish(st, CANCELLED, now);\n    put(st, SOL_OWED, 0);', 'the SOL of a cancelled offer is not paid')
m('lock', 'logic.cancel', 'finish(st, CANCELLED, now);', 'finish(st, CANCELLED, now);\n    st[USDC_PAID] = 1;', 'the USDC of a cancelled offer counts as paid')
m('rule', 'logic.cancel', 'finish(st, CANCELLED, now)', 'finish(st, REPAID, now)', 'a cancelled offer counts as repaid')
m('lock', 'logic.cancel', 'finish(st, CANCELLED, now);', '', 'a cancel does nothing')

m('theft', 'logic.claim', 'if st[PHASE] != ACTIVE {', 'if st[PHASE] == 0 {', 'a repaid loan can be claimed')
m('theft', 'logic.claim', 'if st[PHASE] != ACTIVE {', 'if st[PHASE] != ACTIVE && st[PHASE] != OPEN {', 'an open offer can be claimed')
m('theft', 'logic.claim', 'if !same(st, LENDER, signer, 0, 32) {\n        return Err(Error::ACCOUNT);\n    }', '', 'anybody can claim')
m('lock', 'logic.claim', 'same(st, LENDER,', 'same(st, BORROWER,', 'the borrower claims, not the lender')
m('theft', 'logic.claim', 'num(st, DEADLINE, 8)', 'num(st, DEADLINE, 0)', 'the lender can claim before the deadline')
m('rule', 'logic.claim', 'now < num', 'now <= num', 'the claim is possible one second later')
m('lock', 'logic.claim', 'now < num', 'now > num', 'the claim is possible only before the deadline')
m('rule', 'logic.claim', 'if now < num(st, DEADLINE, 8) as i64 {', 'if (now as u64) < num(st, DEADLINE, 8) {', 'the times are compared without their sign')
m('theft', 'logic.claim', 'num(st, DEADLINE, 8)', 'num(st, ENDED_AT, 8)', 'the claim looks at the wrong time')
m('lock', 'logic.claim', 'finish(st, DEFAULTED, now)', 'finish(st, REPAID, now)', 'a claim gives the collateral back to the borrower')
m('lock', 'logic.claim', 'finish(st, DEFAULTED, now)', 'finish(st, ACTIVE, now)', 'a claim does not end the loan')

m('lock', 'logic.finish', 'st[PHASE] = phase;', '', 'no loan ever ends')
m('rule', 'logic.finish', 'put(st, ENDED_AT, now as u64)', 'put(st, ENDED_AT, 0)', 'the time of the end is not saved')
m('lock', 'logic.ended', 'phase == REPAID || ', '', 'a repaid loan pays nothing')
m('lock', 'logic.ended', 'phase == DEFAULTED || ', '', 'a defaulted loan pays nothing')
m('lock', 'logic.ended', ' || phase == CANCELLED', '', 'a cancelled offer pays nothing')
m('theft', 'logic.ended', 'phase == REPAID || ', 'phase == REPAID || phase == ACTIVE || ', 'a running loan pays the borrower')
m('theft', 'logic.ended', 'phase == REPAID || ', 'phase == REPAID || phase == OPEN || ', 'an open offer pays the maker and stays open')

m('theft', 'logic.receiver', 'st[PHASE] == DEFAULTED', 'st[PHASE] == CANCELLED', 'after a default the borrower gets the collateral')
m('theft', 'logic.receiver', 'st[PHASE] == DEFAULTED', 'st[PHASE] != CANCELLED', 'after a repayment the coins are exchanged')
m('same', 'logic.receiver', 'st[PHASE] == DEFAULTED', '(st[PHASE] == DEFAULTED || st[PHASE] == CANCELLED)', 'after a cancel both keys are the maker, so the exchange changes nothing')
m('theft', 'logic.receiver', 'coin == st[KIND]', 'coin != st[KIND]', 'borrower and lender are exchanged')
m('theft', 'logic.receiver', 'other(coin)', 'coin', 'nothing is exchanged after a default')

m('theft', 'logic.pay_sol', 'ended(st)?;', '', 'the SOL is paid out of a running loan')
m('theft', 'logic.pay_sol', 'put(st, SOL_OWED, 0);', '', 'the SOL can be paid again and again')
m('theft', 'logic.pay_sol', 'num(st, SOL_OWED, 8)', 'num(st, COLLATERAL, 8)', 'the payout takes the wrong amount')
m('theft', 'logic.pay_sol', 'receiver(st, SOL)', 'receiver(st, USDC)', 'the SOL goes to the receiver of the USDC')
m('theft', 'logic.pay_sol', 'receiver(st, SOL)', 'maker(st)', 'the SOL goes to the maker')
m('rule', 'logic.pay_sol', 'put(st, SOL_OWED, 0);', 'if amount == 0 {\n        return Err(Error::PHASE);\n    }\n    put(st, SOL_OWED, 0);', 'a payout of zero is refused')
m('lock', 'logic.pay_sol', 'ended(st)?;', 'ended(st)?;\n    if st[USDC_PAID] == 0 {\n        return Err(Error::PHASE);\n    }', 'the SOL must wait for the USDC')
m('theft', 'logic.pay_usdc', 'ended(st)?;', '', 'the USDC is paid out of a running loan')
m('lock', 'logic.pay_usdc', 'st[USDC_PAID] = 1;', '', 'the USDC never counts as paid: no refund')
m('theft', 'logic.pay_usdc', 'st[USDC_PAID] = 1;', 'st[SOL_OWED] = 0;', 'the payout of the USDC forgets a part of the SOL')
m('theft', 'logic.pay_usdc', 'receiver(st, USDC)', 'receiver(st, other(USDC))', 'the USDC goes to the receiver of the SOL')
m('lock', 'logic.pay_usdc', 'ended(st)?;', 'ended(st)?;\n    if num(st, SOL_OWED, 8) != 0 {\n        return Err(Error::PHASE);\n    }', 'the USDC must wait for the SOL')
m('lock', 'logic.pay_usdc', 'ended(st)?;', 'ended(st)?;\n    if st[USDC_PAID] == 1 {\n        return Err(Error::PHASE);\n    }', 'USDC that arrives later stays for ever')

m('same', 'logic.refund', 'ended(st)?;', '', 'the USDC is marked as paid only after the end, so the next check is enough')
m('theft', 'logic.refund', 'num(st, SOL_OWED, 8) != 0 || ', '', 'a refund takes the SOL that is still owed')
m('theft', 'logic.refund', ' || st[USDC_PAID] == 0', '', 'a refund before the USDC is paid')
m('theft', 'logic.refund', '!= 0 || st', '!= 0 && st', 'a refund when only one side is paid')
m('same', 'logic.refund', 'balance <= minimum', 'balance < minimum', 'for equal numbers the difference is zero anyway')
m('rule', 'logic.refund', 'return Ok(0);', 'return Err(Error::AMOUNT);', 'a refund of nothing is refused')
m('rule', 'logic.refund', 'if balance <= minimum {\n        return Ok(0);\n    }', '', 'a refund below the minimum panics')
m('rule', 'logic.refund', 'Ok(balance - minimum)', 'Ok(balance)', 'the refund takes the minimum too')
m('lock', 'logic.refund', 'Ok(balance - minimum)', 'Ok(minimum)', 'the refund has the wrong amount')
m('lock', 'logic.refund', 'Ok(balance - minimum)', 'Ok(balance - minimum - 1)', 'one lamport stays behind')

# ---------------------------------------------------------------- actions.rs
m('lock', 'actions.run', 'logic::REPAY => repay(h, d)', 'logic::REPAY => if d.len() == 1 { repay(h, d) } else { accept(h, d) }', 'repay calls accept')
m('lock', 'actions.run', 'logic::REFUND => refund(h)', 'logic::REFUND => if d.len() == 2 { refund(h) } else { pay_out(h, 0) }', 'refund calls the payout')
m('lock', 'actions.run', 'pay_out(h, d[1])', 'pay_out(h, 0)', 'the USDC cannot be paid out')

m('rule', 'actions.create', 'count(h, 6)?;', '', 'the number of accounts is not checked')
m('rule', 'actions.create', 'signed(h, maker)?;', '', 'an offer in the name of somebody who did not sign')
m('lock', 'actions.create', 'logic::num(d, 1, 8)', 'logic::num(d, 1, 4)', 'the address is made from half of the id')
m('lock', 'actions.create', 'is(h, l, &address)?;', '', 'the offer lies at any address')
m('lock', 'actions.create', 'usdc_account(h, u, l)?;', '', 'the USDC goes to any account')
m('lock', 'actions.create', 'token(h, u)?;', '', 'an offer without a USDC account')
m('lock', 'actions.create', 'token(h, u)?;', 'token(h, u)?;\n    if h.lamports(l) != 0 {\n        return Err(Error::ACCOUNT);\n    }', 'anybody can block an offer by sending SOL to its address')
m('theft', 'actions.create', 'bring(h, &stake, maker, source, l, u)?;', '', 'the maker brings nothing')
m('theft', 'actions.create', 'bring(h, &stake, maker, source, l, u)?;', 'bring(h, &stake, maker, source, l, u)?;\n    bring(h, &stake, maker, source, l, u)?;', 'the maker brings his side twice')
m('lock', 'actions.create', 'h.save(l, &st)', 'Ok(())', 'the offer is not saved')
m('lock', 'actions.create', 'h.create_loan(maker, l, &st)?;', '', 'the account is not made')
m('rule', 'actions.create', 'h.create_loan(maker, l, &st)?;\n    bring(h, &stake, maker, source, l, u)?;', 'bring(h, &stake, maker, source, l, u)?;\n    h.create_loan(maker, l, &st)?;', 'the stake arrives before the rent, so it pays the rent')

m('theft', 'actions.accept', 'signed(h, taker)?;', '', 'somebody accepts who did not sign')
m('rule', 'actions.accept', 'count(h, 8)?;', '', 'the number of accounts is not checked')
m('lock', 'actions.accept', 'usdc_account(h, u, l)?;', '', 'the USDC goes to any account')
m('theft', 'actions.accept', 'bring(h, &stake, taker, source, l, u)?;', '', 'the taker brings nothing')
m('theft', 'actions.accept', 'h.save(l, &st)?;', '', 'the loan is not saved: the offer can be accepted again')
m('lock', 'actions.accept', 'let principal =', 'is(h, borrower, &logic::key(&st, BORROWER))?;\n    let principal =', 'the borrower must be listed with his wallet, also for USDC')
m('theft', 'actions.accept', 'logic::num(&st, PRINCIPAL, 8)', 'logic::num(&st, logic::REPAYMENT, 8)', 'the borrower gets the repayment, not the principal')
m('theft', 'actions.accept', '&logic::key(&st, BORROWER)', '&logic::key(&st, logic::LENDER)', 'the lender gets the principal')
m('theft', 'actions.accept', '&logic::key(&st, BORROWER)', '&h.key(borrower)', 'the principal goes to any account')
m('lock', 'actions.accept', '        principal,\n', '        0,\n', 'the borrower gets nothing')
m('theft', 'actions.accept', '&h.treasury()', '&h.key(treasury)', 'the fee goes to any account')
m('theft', 'actions.accept', 'logic::fee(principal)', 'principal', 'the treasury gets the principal too')
m('lock', 'actions.accept', 'send(h, &st, l, u, treasury, &h.treasury(), logic::fee(principal))', 'Ok(())', 'the fee stays in the loan')
m('same', 'actions.accept', 'let principal = logic::num(&st, PRINCIPAL, 8);\n', 'let principal = logic::num(&st, PRINCIPAL, 8) + 0;\n', 'plus zero')

m('rule', 'actions.repay', 'signed(h, payer)?;', '', 'the payer of a repayment of zero did not sign')
m('rule', 'actions.repay', 'count(h, 6)?;', '', 'the number of accounts is not checked')
m('theft', 'actions.repay', 'usdc_account(h, u, l)?;', '', 'the repayment goes to any USDC account')
m('theft', 'actions.repay', 'bring(h, &payment, payer, source, l, u)?;', '', 'the payer brings nothing')
m('theft', 'actions.repay', 'h.save(l, &st)', 'Ok(())', 'the repayment is not saved: the money stays and the lender can claim')
m('lock', 'actions.repay', 'let payment =', 'is(h, payer, &logic::key(&st, BORROWER))?;\n    let payment =', 'only the borrower can repay')
m('lock', 'actions.repay', 'let payment =', 'if !h.is_signer(source) {\n        return Err(Error::SIGNER);\n    }\n    let payment =', 'a second signature is needed')
m('lock', 'actions.repay', 'let payment =', 'if h.token(source).is_none() {\n        return Err(Error::TOKEN);\n    }\n    let payment =', 'the payer needs a USDC account also for SOL')

m('theft', 'actions.cancel_or_claim', 'signed(h, signer)?;', '', 'cancel and claim without a signature')
m('rule', 'actions.cancel_or_claim', 'count(h, 2)?;', '', 'the number of accounts is not checked')
m('lock', 'actions.cancel_or_claim', 'count(h, 2)', 'count(h, 3)', 'a third account is needed')
m('lock', 'actions.cancel_or_claim', 'action == logic::CANCEL', 'action != logic::CANCEL', 'cancel and claim are exchanged')
m('lock', 'actions.cancel_or_claim', 'h.save(l, &st)', 'Ok(())', 'cancel and claim are not saved')

m('lock', 'actions.pay_out', 'coin == logic::SOL', 'coin == logic::USDC', 'the payouts are exchanged')
m('lock', 'actions.pay_out_sol', 'let mut st = load(h, l)?;', 'signed(h, receiver)?;\n    let mut st = load(h, l)?;', 'the receiver must sign')
m('rule', 'actions.pay_out_sol', 'count(h, 2)?;', '', 'the number of accounts is not checked')
m('theft', 'actions.pay_out_sol', 'h.save(l, &st)?;', '', 'the payout is not saved: it can be made again')
m('theft', 'actions.pay_out_sol', '&logic::key(&st, to)', '&h.key(receiver)', 'the SOL goes to anybody')
m('theft', 'actions.pay_out_sol', '&logic::key(&st, to)', '&logic::key(&st, BORROWER)', 'the SOL always goes to the borrower')
m('lock', 'actions.pay_out_sol', 'send_sol(h, l, receiver, &logic::key(&st, to), amount)', 'Ok(())', 'the SOL counts as paid but stays')
m('same', 'actions.pay_out_sol', 'h.save(l, &st)?;\n    send_sol(h, l, receiver, &logic::key(&st, to), amount)', 'send_sol(h, l, receiver, &logic::key(&st, to), amount)?;\n    h.save(l, &st)', 'saved after the payment, in the same call')

m('lock', 'actions.pay_out_usdc', 'let mut st = load(h, l)?;', 'signed(h, receiver)?;\n    let mut st = load(h, l)?;', 'the receiver must sign')
m('rule', 'actions.pay_out_usdc', 'count(h, 4)?;', '', 'the number of accounts is not checked')
m('lock', 'actions.pay_out_usdc', 'usdc_account(h, u, l)?;', '', 'another account counts as the USDC account of the loan')
m('lock', 'actions.pay_out_usdc', 'token(h, u)?', 'token(h, receiver)?', 'the amount is read from the receiver')
m('theft', 'actions.pay_out_usdc', '&logic::key(&st, to)', '&logic::key(&st, logic::LENDER)', 'the USDC always goes to the lender')
m('lock', 'actions.pay_out_usdc', 'send_usdc(h, &st, l, u, receiver, &logic::key(&st, to), amount)?;', '', 'no USDC is sent, so the account cannot be closed')
m('lock', 'actions.pay_out_usdc', 'send_usdc(h, &st, l, u, receiver, &logic::key(&st, to), amount)?;\n    h.close(u, l, &st)?;', 'h.close(u, l, &st)?;\n    send_usdc(h, &st, l, u, receiver, &logic::key(&st, to), amount)?;', 'closed before the payment')
m('lock', 'actions.pay_out_usdc', 'let (_, amount) = token(h, u)?;', 'let (_, amount) = token(h, u)?;\n    if amount == 0 {\n        return Err(Error::TOKEN);\n    }', 'an empty USDC account is not closed: no refund')
m('lock', 'actions.pay_out_usdc', 'h.close(u, l, &st)?;', '', 'the deposit of the USDC account stays')
m('lock', 'actions.pay_out_usdc', 'h.save(l, &st)', 'Ok(())', 'the payout is not saved: no refund')

m('theft', 'actions.refund', '&logic::key(&st, logic::maker(&st))', '&h.key(maker)', 'the refund goes to anybody')
m('theft', 'actions.refund', 'logic::maker(&st)', 'BORROWER', 'the refund always goes to the borrower')
m('lock', 'actions.refund', 'let st = load(h, l)?;', 'signed(h, maker)?;\n    let st = load(h, l)?;', 'the maker must sign the refund')
m('rule', 'actions.refund', 'count(h, 2)?;', '', 'the number of accounts is not checked')
m('lock', 'actions.refund', 'h.lamports(l)', 'h.lamports(maker)', 'the refund looks at the balance of the maker')

m('lock', 'actions.bring', 'return Ok(());', 'return Err(Error::AMOUNT);', 'a stake or a repayment of zero is refused')
m('lock', 'actions.bring', 'if p.amount == 0 {\n        return Ok(());\n    }', '', 'a transfer of zero is made, and can be refused')
m('theft', 'actions.bring', 'p.coin == logic::SOL', 'p.coin == logic::USDC', 'the wrong coin is taken')
m('theft', 'actions.bring', 'h.sol_in(signer, l, p.amount)', 'Ok(())', 'SOL is never taken')
m('theft', 'actions.bring', 'h.sol_in(signer, l, p.amount)', 'h.sol_in(signer, source, p.amount)', 'the SOL goes to another account')
m('theft', 'actions.bring', 'h.usdc_in(source, u, signer, p.amount)', 'h.usdc_in(source, source, signer, p.amount)', 'the USDC goes back to the payer')
m('lock', 'actions.bring', 'h.usdc_in(source, u, signer, p.amount)', 'h.usdc_in(source, u, l, p.amount)', 'the loan must sign for the payer')
m('theft', 'actions.send', 'st[KIND] == logic::SOL', 'st[KIND] == logic::USDC', 'principal and fee leave in the wrong coin')

m('lock', 'actions.send_sol', 'return Ok(());', 'return Err(Error::AMOUNT);', 'a payment of zero is refused')
m('lock', 'actions.send_sol', 'if amount == 0 {\n        return Ok(());\n    }', '', 'the receiver is checked although nothing is owed')
m('theft', 'actions.send_sol', 'is(h, to, key)?;', '', 'the SOL goes to any account')
m('lock', 'actions.send_sol', 'h.set_lamports(l, logic::sub(h.lamports(l), amount)?);', 'logic::sub(h.lamports(l), amount)?;', 'the loan does not pay, so the network refuses')
m('lock', 'actions.send_sol', 'h.set_lamports(to, logic::add(h.lamports(to), amount)?);', '', 'the receiver gets nothing, so the network refuses')
m('lock', 'actions.send_sol', 'logic::add(h.lamports(to), amount)?', 'amount', 'the receiver loses what he had')
m('lock', 'actions.send_sol', 'logic::sub(h.lamports(l), amount)?', 'logic::sub(amount, amount)?', 'the loan is emptied')
m('same', 'actions.send_sol', 'h.set_lamports(l, logic::sub(h.lamports(l), amount)?);\n    h.set_lamports(to, logic::add(h.lamports(to), amount)?);', 'h.set_lamports(to, logic::add(h.lamports(to), amount)?);\n    h.set_lamports(l, logic::sub(h.lamports(l), amount)?);', 'first the receiver, then the loan: they are never the same account')

m('lock', 'actions.send_usdc', 'return Ok(());', 'return Err(Error::AMOUNT);', 'a payment of zero is refused')
m('lock', 'actions.send_usdc', 'if amount == 0 {\n        return Ok(());\n    }', '', 'the receiver is checked although nothing is owed')
m('rule', 'actions.send_usdc', 'is(h, to, &h.ata(key))?;', '', 'the USDC goes to any account of the receiver')
m('theft', 'actions.send_usdc', 'if owner != *key {\n        return Err(Error::TOKEN);\n    }', '', 'the USDC goes to an account that was given away')
m('lock', 'actions.send_usdc', 'owner != *key', 'owner == *key', 'only an account that was given away is paid')
m('lock', 'actions.send_usdc', 'h.usdc_out(u, to, l, amount, st)', 'h.usdc_out(u, u, l, amount, st)', 'the USDC goes back to the loan')
m('lock', 'actions.send_usdc', 'h.usdc_out(u, to, l, amount, st)', 'h.usdc_out(u, to, l, amount - 1, st)', 'one unit less is sent')

m('lock', 'actions.count', 'h.count() != n', 'h.count() <= n', 'the right number of accounts is refused')
m('rule', 'actions.count', 'h.count() != n', 'h.count() < n', 'more accounts pass')
m('theft', 'actions.signed', '!h.is_signer(i)', '!h.is_signer(i) && h.count() == 0', 'a missing signature passes')
m('lock', 'actions.signed', '!h.is_signer(i)', 'h.is_signer(i)', 'a signature is refused')
m('theft', 'actions.is', 'return Err(Error::ACCOUNT);', '', 'a wrong account passes')
m('theft', 'actions.usdc_account', '&h.ata(&h.key(l))', '&h.ata(&h.key(0))', 'the USDC account of the first account counts')
m('rule', 'actions.load', '!h.is_ours(l) || ', '', 'an account of another program counts as a loan, until the network refuses to write it')
m('same', 'actions.load', 'h.data_len(l) != LEN', 'h.data_len(l) < LEN', 'a longer account then panics when it is read, so it is refused too')
m('lock', 'actions.load', 'h.data_len(l) != LEN', 'h.data_len(l) == LEN', 'every loan is refused')


def body(text, place):
    """Where the function (or the whole file) begins and ends."""
    file, _, fn = place.partition('.')
    if not fn: return file, 0, len(text[file])
    found = [x.start() for x in re.finditer(r'(?m)^(?:pub )?fn ' + re.escape(fn) + r'\b', text[file])]
    assert len(found) == 1, f'function not found once: {place}'
    return file, found[0], text[file].index('\n}\n', found[0]) + 3

def plant(text, place, old, new):
    file, a, b = body(text, place)
    part = text[file][a:b]
    assert part.count(old) == 1, f'{place}: found {part.count(old)} times: {old!r}'
    assert old != new
    return {**text, file: text[file][:a] + part.replace(old, new) + text[file][b:]}

def modules():
    """The files after Core in the order of check.sh."""
    return re.search(r'(?m)^mine=\((.*)\)', open(HERE + '/check.sh').read()).group(1).split()

LIKELY = {'pay_out': 'PayOut', 'pay_out_sol': 'PayOut', 'pay_out_usdc': 'PayOut', 'pay_sol': 'PayOut', 'pay_usdc': 'PayOut', 'cancel': 'Cancel', 'cancel_or_claim': 'Cancel',
          'claim': 'Claim', 'repay': 'Repay', 'refund': 'Refund', 'accept': 'Accept', 'create': 'Create'}
def order(mine, place):
    """All files, each after what it imports, and the file about the changed function as early as possible."""
    done = []
    def add(f):
        if f not in mine or f in done: return
        for g in re.findall(r'(?m)^import (\S+)', open(f'{HERE}/{f}.lean').read()): add(g)
        done.append(f)
    for f in [LIKELY.get(place.partition('.')[2]), *mine]: add(f)
    return done

def call(cmd, **env):
    # d=1: one thread for the garbage collector of Aeneas; with many it needs five times as long
    r = subprocess.run(['nice', *cmd], capture_output=True, text=True, env={**os.environ, 'OCAMLRUNPARAM': 'd=1', **env})
    return r.returncode, r.stdout + r.stderr

def folder(d, proof, program, text):
    """A private copy of the proof and of the program, at the places where the two scripts look."""
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d + '/proof')
    os.symlink(ROOT + '/artifacts', d + '/artifacts')
    os.symlink(ROOT + '/proof/spec', d + '/proof/spec')
    shutil.copytree(proof, d + '/proof/code', ignore=shutil.ignore_patterns('Core', '__pycache__'))
    shutil.copytree(program + '/src', d + '/program/src')
    shutil.copy(program + '/Cargo.toml', d + '/program/')
    for file, t in text.items(): open(f'{d}/program/src/{file}.rs', 'w').write(t)
    os.makedirs(d + '/out/Core')

NAMES = """import Core.Funs
open Lean in
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `Core.Funs | throwError "no Core.Funs"
  for x in env.header.moduleData[i]!.constants do
    let inside := fun n => env.getModuleIdxFor? n == some i
    let used := (x.type.getUsedConstants ++ ((x.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).filter inside
    IO.println s!"NAME {x.name} {x.type.hash} {((x.value? (allowOpaque := true)).map (·.hash)).getD 0} {" ".intercalate (used.toList.map toString)}"
"""
def constants(d):
    """What Lean made of Core/Funs.lean: every name with its type, its value and the names in it, also the small lemmas that Lean makes itself."""
    lib = ROOT + '/artifacts/refine/backends/lean'
    path = ':'.join([d + '/out', lib + '/.lake/build/lib/lean', *glob.glob(lib + '/.lake/packages/*/.lake/build/lib/lean')])
    open(d + '/Names.lean', 'w').write(NAMES)
    r, log = call([os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'), d + '/Names.lean'], LEAN_PATH=path)
    found = {x[1]: (x[2], x[3], x[4:]) for x in (y.split() for y in log.split('\n')) if x[:1] == ['NAME']}
    assert not r and len(found) > 100, log[-500:]
    return found

def reusable(proof, mine, old, new):
    """The files that Lean would build again without any difference: they name no definition that differs or uses one that does, and import only such files."""
    names = {n for n in old if old[n] != new.get(n)}
    while True:
        more = {n for n in old if n not in names and names & set(old[n][2])}
        if not more: break
        names |= more
    names = {re.sub(r'^loan_core\.', '', n) for n in names}
    keep = []
    for f in mine:
        t = open(f'{proof}/{f}.lean').read()
        words = set(re.findall(r'[\w.\']+', re.sub(r'(?s)/-.*?-/|--[^\n]*', '', t)))
        named = any(w == n or w.startswith(n + '.') or w.endswith('.' + n) for w in words for n in names)
        if not named and all(g in keep or g in SPEC or g == 'Core.Funs' for g in re.findall(r'(?m)^import (\S+)', t)): keep.append(f)
    return keep

def first_error(d, module, log):
    """The theorem with the first error of Lean. None if the error is not in a proof: then it says nothing about the mistake."""
    if module in CORE + SPEC: return None
    e = re.search(re.escape(module) + r'\.lean:(\d+):\d+: error(.*)', log)
    if not e or re.search(r"[Uu]nknown (constant|identifier) .(loan_core\.)?(logic|actions)\.", log): return None      # a name is gone
    lines = open(f'{d}/proof/code/{module}.lean').read().split('\n')[:int(e.group(1))]
    names = [x.group(1) for x in (re.match(r'(?:@\[.*?\] )?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|instance)\s+(\S+)', y) for y in lines) if x]
    return names[-1] if names else None

def main():
    args = sys.argv[1:]
    if '--list' in args:
        for i, (kind, place, _, _, why) in enumerate(M): print(f'{i:3} {kind:5} {place}: {why}')
        return 0
    out = None
    if '--out' in args: i = args.index('--out'); out = os.path.abspath(args[i + 1]); del args[i:i + 2]
    if not args: print(__doc__); return 2
    program, words = os.path.abspath(args[0]), args[1:]
    out = out or tempfile.mkdtemp(prefix='mutate-')
    os.makedirs(out, exist_ok=True)
    text = {f: open(f'{program}/src/{f}.rs').read() for f in ('logic', 'actions')}
    planted = [(i, *x[:2], x[4], plant(text, *x[1:4])) for i, x in enumerate(M)]           # checks all of them first
    assert len({tuple(p[4].items()) for p in planted}) == len(M), 'the same mistake twice'
    def wanted(p):
        for w in words:
            n = re.fullmatch(r'(\d+)(?:-(\d+))?', w)
            if (int(n.group(1)) <= p[0] <= int(n.group(2) or n.group(1))) if n else w in f'{p[2]}: {p[3]}': return True
        return not words
    planted = [p for p in planted if wanted(p)]
    mine = modules()

    # The unchanged program: the translation must be the one in Core/, and everything must build.
    base, t = out + '/base', time.time()
    folder(base, HERE, program, text)
    code = base + '/proof/code'
    r, log = call([code + '/extract.sh', base + '/program'])
    if r: print(log); return 1
    for f in ('Types', 'Funs'):
        assert open(f'{code}/Core/{f}.lean').read() == open(f'{HERE}/Core/{f}.lean').read(), 'Core/ is not the translation of this program'
    r, log = call([code + '/check.sh', base + '/program', *CORE, *SPEC, *mine], OUT=base + '/out')
    if r: print(log); return 1
    names = constants(base)
    print(f'unchanged: translated again, the same; all {len(mine)} files build ({time.time() - t:.0f} s)', flush=True)

    d, bad, first, results = out + '/work', [], {}, []
    for n, (i, kind, place, why, changed) in enumerate(planted, 1):
        t = time.time()
        folder(d, base + '/proof/code', program, changed)      # the copy: the real files may change meanwhile
        code = d + '/proof/code'
        r, log = call([code + '/extract.sh', d + '/program'])
        if r: verdict = 'NOT TRANSLATED: ' + ' '.join((re.search(r'(?s)error.*', log) or re.search(r'(?s).*', log)).group(0).split())[:200]
        else:
            same = {f: open(f'{code}/Core/{f}.lean').read() == open(f'{base}/proof/code/Core/{f}.lean').read() for f in ('Types', 'Funs')}
            tested = base + '/proof/code'
            keep = SPEC + (CORE[:1] if same['Types'] else [])
            def link(files):
                for f in files:
                    for x in glob.glob(f'{base}/out/{f}.*'): os.link(x, x.replace(base, d, 1))
            def build(files): return call([code + '/check.sh', d + '/program', *files], OUT=d + '/out')
            link(keep)
            r, log = build([f for f in CORE if f not in keep])
            if not r:
                fast = reusable(tested, mine, names, constants(d)) if same['Types'] else []
                link(fast)
                r, log = build([f for f in order(mine, place) if f not in fast])
                if not r and fast:                                          # nobody noticed? then once more with everything built again, to be sure
                    for f in mine:
                        for x in glob.glob(f'{d}/out/{f}.*'): os.remove(x)
                    r, log = build(order(mine, place))
            if not r: verdict = 'NOT NOTICED'
            else:
                failed = re.search(r'(?m)^failed: (\S+)', log)
                where = failed and first_error(d, failed.group(1), log)
                verdict = f'{failed.group(1)}, {where}' if where else 'NO CLEAR ERROR: ' + log[-300:]
                if where: first[failed.group(1)] = first.get(failed.group(1), 0) + 1
        open(f'{out}/{i:03}.log', 'w').write(f'{kind} {place}: {why}\n{log}')
        noticed = not verdict.startswith('NO')                               # also not if it is not clear why the build failed
        if not noticed and kind != 'same' or verdict.startswith(('NOT TRANSLATED', 'NO CLEAR')): bad.append((i, verdict))
        results.append((kind, noticed))
        print(f'{i:3} {kind:5} {place}: {why} -> {verdict} ({time.time() - t:.0f} s)', flush=True)
    shutil.rmtree(d, ignore_errors=True)
    for kind in ('lock', 'theft', 'rule', 'same'):
        x = [y for k, y in results if k == kind]
        if x: print(f'{kind}: {sum(x)} of {len(x)} noticed')
    print('failed first: ' + ', '.join(f'{k} {v}' for k, v in sorted(first.items(), key=lambda y: -y[1])))
    print('mutate: ok' if not bad else f'mutate: {len(bad)} to look at: {[i for i, _ in bad]}')
    return 1 if bad else 0

if __name__ == '__main__': sys.exit(main())
