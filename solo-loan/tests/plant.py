#!/usr/bin/env python3
"""Plants one mistake at a time in a copy of the program, builds it and runs the tests on it. Every mistake must
make a test fail. Usage: python3 -B plant.py [same] [name ...]; without names all of BUGS and NEW.

First the unchanged program must pass every file (control), or nothing here proves anything. A file notices a
mistake only if it ends with 'test result: FAILED' and names the failed test; a crash or a full memory does not
count. The quick files always run. slots, strange and races run only if fewer than two files noticed the mistake;
the line says so. `same` plants the changes of SAME, which cannot matter; they run every file.
PLANT_DIR keeps the copies, logs and results.txt. A name that is in results.txt already is not run again."""
import concurrent.futures, hashlib, os, pathlib, re, shutil, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
PROGRAM = HERE.parent / 'program'
QUICK = ['life', 'wrong', 'compiled', 'special', 'cpi', 'random']
SLOW = ['slots', 'strange', 'races']
# compute_units only prints a report. The two tests of slots run one after the other, to stop at the first that fails.
RUNS = {'special': [['--skip', 'compute_units']],
        'slots': [['one_wrong_thing_in_every_slot'], ['every_byte_of_the_record']],
        'races': [['--skip', 'any_seq', '--skip', 'three_in', '--skip', 'zeros']]}
L, A, G = 'src/lib.rs', 'src/actions.rs', 'src/logic.rs'

# Pieces of the program that several mistakes share.
FEE = '    p / 100 + if p % 100 == 0 { 0 } else { 1 }'
SOL_OUT = '    is(h, to, key)?;\n    h.set_lamports(l,'
USDC_IN = '        h.usdc_in(source, u, signer, p.amount)'
OWNER = 'if owner != *key {'
CREATE = '        let create = CreateAccountAllowPrefund::with_minimum_balance(\n            payer,\n            l,\n            LEN as u64,\n            self.program,\n            None,\n        );\n'
REPAY_AMOUNT = '    let coin = st[KIND];\n    let amount = num(st, REPAYMENT, 8);'
ACCEPT_TAIL = '\n        return Err(Error::PHASE);\n    }\n    if !same(st, TERMS, d, 1, 30) {'
ACCEPT_PHASE = '    if st[PHASE] != OPEN {' + ACCEPT_TAIL
REPAY_TAIL = '\n        return Err(Error::PHASE);\n    }\n    if !same(st, TERMS, d, 1, 30) ||'
REPAY_PHASE = '    if st[PHASE] != ACTIVE {' + REPAY_TAIL
CANCEL_TAIL = '\n        return Err(Error::PHASE);\n    }\n    let maker'
CANCEL_PHASE = '    if st[PHASE] != OPEN {' + CANCEL_TAIL
CLAIM_TAIL = '\n        return Err(Error::PHASE);\n    }\n    if !same(st, LENDER'
CLAIM_PHASE = '    if st[PHASE] != ACTIVE {' + CLAIM_TAIL
SIZE = '    if d.len() != length(action) {'
U_CHECK = '    usdc_account(h, u, l)?;\n'
U_ACCEPT = U_CHECK + '    let stake = logic::accept'
U_REPAY = U_CHECK + '    let payment = logic::repay'
U_IS_TOKEN = '    token(h, u)?;\n'
REPAY = '    let payment = logic::repay(&mut st, d, h.now()?)?;\n'
IF_CANCEL = '    if action == logic::CANCEL {\n'
PAY_SOL = '    let (to, amount) = logic::pay_sol(&mut st)?;\n'
PAY_USDC = '    let to = logic::pay_usdc(&mut st)?;\n'
REFUND = '    let amount = logic::refund('
PRINCIPAL = '    let principal = logic::num(&st, PRINCIPAL, 8);\n'
FEE_OUT = '    send(h, &st, l, u, treasury, &h.treasury(), logic::fee(principal))'
OURS = 'self.accounts[i].owned_by(self.program)'
TOKEN = 'TokenAccount::from_account_view(&self.accounts[i]).'
FROZEN = TOKEN + 'is_ok_and(|t| t.is_frozen())'

def no_if(condition, error):
    return f'    if {condition} {{\n        return Err(Error::{error});\n    }}\n'
def ask(what):
    """One more method of Host, for a mistake that looks at something the program never asks for."""
    return [(A, '    fn treasury(&self) -> Key;\n', '    fn treasury(&self) -> Key;\n    fn ask(&self, i: usize) -> bool;\n'),
            (L, '    fn treasury(&self) -> Key {', f'    fn ask(&self, i: usize) -> bool {{\n        {what}\n    }}\n    fn treasury(&self) -> Key {{')]
def before_sol(condition):
    return '    is(h, to, key)?;\n' + no_if(condition, 'ACCOUNT') + '    h.set_lamports(l,'
def before_repay(text):
    return U_CHECK + text + '    let payment = logic::repay'
def longer(action):
    return f'    if d.len() != length(action) && !(action == {action} && d.len() > length(action)) {{'
def more(n):
    return no_if(f'h.count() < {n}', 'ACCOUNT').strip()
RENT_ROSE = no_if('h.lamports(l) < h.rent()? + logic::num(&st, logic::SOL_OWED, 8)', 'PHASE')
A_YEAR = no_if('h.now()? - logic::num(&st, logic::ENDED_AT, 8) as i64 > 31_536_000', 'PHASE')

# name: (file, old text, new text), or a list of these. The old text must occur exactly once.
BUGS = {
    'create_no_compare': (A, '    is(h, l, &address)?;\n', '    let _ = &address;\n'),
    'create_u_not_compared': (A, '    is(h, l, &address)?;\n    usdc_account(h, u, l)?;\n', '    is(h, l, &address)?;\n'),
    'zeros_are_open': (G, 'pub const OPEN: u8 = 1;', 'pub const OPEN: u8 = 0;'),
    'owner_of_loan_not_checked': (A, '!h.is_ours(l) || ', ''),
    'length_not_checked': (A, ' || h.data_len(l) != LEN', ' || h.data_len(l) < LEN'),
    'fee_rounded_down': (G, 'if p % 100 == 0 { 0 } else { 1 }', '0'),
    'no_swap_after_default': (G, 'if st[PHASE] == DEFAULTED {', 'if st[PHASE] == 99 {'),
    # Swapping after a cancel is not in the list: both keys are the maker then, so nothing changes.
    'repay_clears_sol_owed': (G, '    if coin == SOL {\n        put(st, SOL_OWED, amount);\n    }\n    finish', '    put(st, SOL_OWED, if coin == SOL { amount } else { 0 });\n    finish'),
    'sol_owed_not_cleared': (G, '    put(st, SOL_OWED, 0);\n    Ok((', '    Ok(('),
    'usdc_paid_not_set': (G, '    st[USDC_PAID] = 1;\n', ''),
    'refund_before_sol_paid': (G, 'num(st, SOL_OWED, 8) != 0 || ', ''),
    'refund_before_usdc_paid': (G, ' || st[USDC_PAID] == 0', ''),
    'refund_takes_all': (G, 'Ok(balance - minimum)', 'Ok(balance)'),
    'refund_to_anyone': (A, '    send_sol(h, l, maker, &logic::key(&st, logic::maker(&st)), amount)', '    let key = h.key(maker);\n    send_sol(h, l, maker, &key, amount)'),
    'claim_one_second_late': (G, 'if now < num(st, DEADLINE, 8) as i64', 'if now <= num(st, DEADLINE, 8) as i64'),
    'claim_any_time': (G, 'if now < num(st, DEADLINE, 8) as i64', 'if now < 0'),
    'repay_not_late': (G, '    let coin = st[KIND];\n    let amount = num(st, REPAYMENT, 8);', '    if now >= num(st, DEADLINE, 8) as i64 {\n        return Err(Error::EARLY);\n    }\n    let coin = st[KIND];\n    let amount = num(st, REPAYMENT, 8);'),
    'terms_not_compared_accept': (G, '    if !same(st, TERMS, d, 1, 30) {\n', '    if false {\n'),
    'borrower_not_compared': (G, ' || !same(st, BORROWER, d, 31, 32)', ''),
    'signer_not_checked': (A, '    if !h.is_signer(i) {', '    if false {'),
    'cancel_by_anyone': (G, '    if !same(st, maker, signer, 0, 32) {', '    if maker == 999 {'),
    'claim_by_anyone': (G, '    if !same(st, LENDER, signer, 0, 32) {', '    if signer[0] as usize == 999 {'),
    'sol_receiver_not_compared': (A, SOL_OUT, '    let _ = key;\n    h.set_lamports(l,'),
    'usdc_receiver_not_compared': (A, '    is(h, to, &h.ata(key))?;\n', ''),
    'usdc_owner_not_compared': (A, OWNER, 'if owner != owner {'),
    'ended_at_is_deadline': (G, '    put(st, ENDED_AT, now as u64);', '    let _ = now;\n    let d = num(st, DEADLINE, 8);\n    put(st, ENDED_AT, d);'),
    'early_sol_counts': (A, '    bring(h, &stake, maker, source, l, u)?;\n', '    let mut stake = stake;\n    if stake.coin == logic::SOL {\n        stake.amount = stake.amount.saturating_sub(h.lamports(l).saturating_sub(661_775));\n    }\n    bring(h, &stake, maker, source, l, u)?;\n'),
    'wrong_bump': (G, '    st[BUMP] = bump;', '    st[BUMP] = bump ^ 1;'),

    # ---- years, a mixed up byte, a mixed up field
    'claim_ends_after_a_year': (G, '    if now < num(st, DEADLINE, 8) as i64 {\n', '    let late = num(st, DEADLINE, 8) as i64;\n    if now < late || now - late > 31_536_000 {\n'),
    'repay_ends_after_a_year': (G, REPAY_AMOUNT, '    let late = num(st, DEADLINE, 8) as i64;\n    if now > late && now - late > 31_536_000 {\n        return Err(Error::EARLY);\n    }\n' + REPAY_AMOUNT),
    'put_writes_five_bytes': (G, 'while j < 8 {\n        st[i + j] = (x', 'while j < 5 {\n        st[i + j] = (x'),
    'fee_of_the_low_32_bits': (G, FEE, '    let p = p as u32 as u64;\n' + FEE),
    'cancel_compares_four_bytes': (G, '!same(st, maker, signer, 0, 32)', '!same(st, maker, signer, 0, 4)'),
    'claim_compares_31_bytes': (G, '!same(st, LENDER, signer, 0, 32)', '!same(st, LENDER, signer, 0, 31)'),
    'sol_not_to_a_program': ask('self.accounts[i].executable()') + [(A, SOL_OUT, before_sol('h.ask(to)'))],
    'sol_only_to_an_empty_account': (A, SOL_OUT, before_sol('h.data_len(to) != 0')),
    'sol_only_to_a_system_account': ask('self.accounts[i].lamports() != 0 && !self.accounts[i].owned_by(&Address::new_from_array([0; 32]))') + [(A, SOL_OUT, before_sol('h.ask(to)'))],
    'source_must_be_the_ata': (A, USDC_IN, '        is(h, source, &h.ata(&h.key(signer)))?;\n' + USDC_IN),
    'no_delegate_as_payer': (A, USDC_IN, '        if token(h, source)?.0 != h.key(signer) {\n            return Err(Error::TOKEN);\n        }\n' + USDC_IN),
    'receiver_with_a_close_authority_refused': ask(TOKEN + 'is_ok_and(|t| t.has_close_authority())') + [(A, OWNER, 'if owner != *key || h.ask(to) {')],
    'receiver_with_a_delegate_refused': ask(TOKEN + 'is_ok_and(|t| t.has_delegate())') + [(A, OWNER, 'if owner != *key || h.ask(to) {')],
    'signing_loan_key_accepted': (A, '    is(h, l, &address)?;\n', '    if !h.is_signer(l) {\n        is(h, l, &address)?;\n    }\n'),
    'treasury_account_owner_not_checked': (A, OWNER, 'if *key != h.treasury() && owner != *key {'),

    # ---- call data
    'data_create_longer': (G, SIZE, longer('CREATE')),
    'data_cancel_longer': (G, SIZE, longer('CANCEL')),
    'data_accept_longer': (G, SIZE, longer('ACCEPT')),
    'data_accept_shorter': (G, SIZE, '    if d.len() != length(action) && !(action == ACCEPT && d.len() == 30) {'),
    'data_repay_longer': (G, SIZE, longer('REPAY')),
    'data_claim_longer': (G, SIZE, longer('CLAIM')),
    'data_pay_out_longer': (G, SIZE, longer('PAY_OUT')),
    'data_refund_longer': (G, SIZE, longer('REFUND')),
    'data_empty_not_refused': (G, '    if d.len() == 0 {\n        return Err(Error::DATA);\n    }\n', ''),
    'side_two_accepted': (G, 'd[9] > 1', 'd[9] > 2'),
    'kind_two_accepted': (G, 'd[10] > 1', 'd[10] > 2'),
    'coin_two_accepted': (G, 'd[1] > 1', 'd[1] > 2'),
    'action_seven_is_claim': (G, '        _ => 0,', '        _ => 1,'),
    # ---- numbers and keys
    'put_writes_seven_bytes': (G, 'while j < 8 {\n        st[i + j] = (x', 'while j < 7 {\n        st[i + j] = (x'),
    'num_reads_seven_bytes': (G, '    while j < n {\n        x |= ', '    while j < n && j < 7 {\n        x |= '),
    'key_without_last_byte': (G, '    while j < 32 {', '    while j < 31 {'),
    'amount_overflow_wraps': (G, 'match x.checked_add(y) {', 'match Some(x.wrapping_add(y)) {'),
    'amount_overflow_is_the_most': (G, 'match x.checked_add(y) {', 'match Some(x.saturating_add(y)) {'),
    'fee_always_one_more': (G, FEE, '    p / 100 + 1'),
    'fee_99_not_rounded_up': (G, 'if p % 100 == 0 {', 'if p % 100 == 0 || p % 100 == 99 {'),
    'fee_rounded_to_nearest': (G, 'if p % 100 == 0 {', 'if p % 100 < 50 {'),
    'no_fee_below_100': (G, FEE, '    if p < 100 {\n        return 0;\n    }\n' + FEE),
    'fee_panics_near_the_top': (G, FEE, '    (p + 99) / 100'),
    'fee_one_more_for_huge_round_amounts': (G, 'if p % 100 == 0 {', 'if p % 100 == 0 && p < 1 << 53 {'),
    'error_105_and_106_swapped': [(G, 'Error(105)', 'Error(0)'), (G, 'Error(106)', 'Error(105)'), (G, 'Error(0)', 'Error(106)')],
    'error_108_is_110': (G, 'Error(108)', 'Error(110)'),
    'code_other_signer_of_cancel': (G, 'signer, 0, 32) {\n        return Err(Error::ACCOUNT);\n    }\n    finish(st, CANCELLED', 'signer, 0, 32) {\n        return Err(Error::SIGNER);\n    }\n    finish(st, CANCELLED'),
    'code_other_signer_of_claim': (G, 'signer, 0, 32) {\n        return Err(Error::ACCOUNT);\n    }\n    if now', 'signer, 0, 32) {\n        return Err(Error::SIGNER);\n    }\n    if now'),
    'code_deadline_too_large': (G, 'None => return Err(Error::AMOUNT),', 'None => return Err(Error::EARLY),'),
    'code_not_a_token_account': (A, 'None => Err(Error::TOKEN)', 'None => Err(Error::ACCOUNT)'),
    'code_token_account_of_somebody_else': (A, '        return Err(Error::TOKEN);', '        return Err(Error::ACCOUNT);'),
    'code_not_a_loan': (A, 'return Err(Error::LOAN)', 'return Err(Error::ACCOUNT)'),
    'code_refund_too_soon': (G, 'st[USDC_PAID] == 0 {\n        return Err(Error::PHASE)', 'st[USDC_PAID] == 0 {\n        return Err(Error::EARLY)'),
    # ---- who brings what
    'maker_is_always_the_borrower': (G, '    party(st[SIDE])', '    party(st[SIDE] & 0)'),
    'lender_brings_no_fee': (G, '        amount: total,', '        amount: total - fee(p),'),
    'borrower_brings_the_repayment': (G, '            amount: num(st, COLLATERAL, 8),', '            amount: num(st, REPAYMENT, 8),'),
    'principal_limit_only_for_the_lender': (G, '    let total = add(p, fee(p))?;\n    if side == 0 {', '    let total = if side == 0 { 0 } else { add(p, fee(p))? };\n    if side == 0 {'),
    'zero_principal_refused': (G, '    let total = add(p, fee(p))?;\n', '    let total = add(p, fee(p))?;\n    if p == 0 {\n        return Err(Error::AMOUNT);\n    }\n'),
    'zero_collateral_refused': (G, '    let total = add(p, fee(p))?;\n', '    let total = add(p, fee(p))?;\n    if num(st, COLLATERAL, 8) == 0 {\n        return Err(Error::AMOUNT);\n    }\n'),
    'zero_duration_refused': (G, '    let total = add(p, fee(p))?;\n', '    let total = add(p, fee(p))?;\n    if num(st, DURATION, 4) == 0 {\n        return Err(Error::AMOUNT);\n    }\n'),
    'more_than_a_year_refused': (G, '    let total = add(p, fee(p))?;\n', '    let total = add(p, fee(p))?;\n    if num(st, DURATION, 4) > 31_536_000 {\n        return Err(Error::AMOUNT);\n    }\n'),
    'zero_repayment_refused': (G, REPAY_AMOUNT, REPAY_AMOUNT + '\n    if amount == 0 {\n        return Err(Error::AMOUNT);\n    }'),
    'payment_one_unit_short': (A, 'h.sol_in(signer, l, p.amount)', 'h.sol_in(signer, l, p.amount - 1)'),
    'zero_payment_is_made': (A, '    if p.amount == 0 {\n        return Ok(());\n    }\n', ''),
    'source_looked_at_when_sol_is_brought': (A, '    if p.coin == logic::SOL {', '    token(h, source)?;\n    if p.coin == logic::SOL {'),
    # ---- create
    'create_duration_without_top_byte': (G, 'copy(st, TERMS, d, 9, 30)', 'copy(st, TERMS, d, 9, 29)'),
    'create_id_without_top_byte': (G, 'copy(st, ID, d, 1, 8)', 'copy(st, ID, d, 1, 7)'),
    'create_lender_not_written': (G, '    copy(st, LENDER, signer, 0, 32);\n', '    if st[SIDE] == 1 {\n        copy(st, LENDER, signer, 0, 32);\n    }\n'),
    'create_borrower_not_written': (G, '    copy(st, BORROWER, signer, 0, 32);\n', '    if st[SIDE] == 0 {\n        copy(st, BORROWER, signer, 0, 32);\n    }\n'),
    'create_usdc_counts_as_sol_owed': (G, 'if stake.coin == SOL {', 'if stake.coin < 2 {'),
    'create_sol_owed_not_written': (G, 'if stake.coin == SOL {', 'if stake.coin == 9 {'),
    'create_u_may_be_missing': (A, U_IS_TOKEN, ''),
    'create_refuses_usdc_in_u': (A, U_IS_TOKEN, no_if('token(h, u)?.1 != 0', 'TOKEN')),
    'create_refuses_a_frozen_u': ask(FROZEN) + [(A, U_IS_TOKEN, U_IS_TOKEN + no_if('h.ask(u)', 'TOKEN'))],
    'create_refuses_early_sol': (A, U_IS_TOKEN, U_IS_TOKEN + no_if('h.lamports(l) != 0', 'ACCOUNT')),
    'create_full_deposit_on_top_of_early_sol': (L, CREATE, '        let create = Ok(CreateAccountAllowPrefund {\n            to: l,\n            space: LEN as u64,\n            owner: self.program,\n            funding: Some(pinocchio_system::instructions::Funding {\n                from: payer,\n                lamports: pass(pass(Rent::get())?.try_minimum_balance(LEN))?,\n            }),\n        });\n'),
    'create_stake_pays_the_deposit': (A, '    h.create_loan(maker, l, &st)?;\n    bring(h, &stake, maker, source, l, u)?;\n', '    bring(h, &stake, maker, source, l, u)?;\n    h.create_loan(maker, l, &st)?;\n'),
    'create_without_a_signature': (A, '    signed(h, maker)?;\n', ''),
    'create_id_zero_refused': (A, '    signed(h, maker)?;\n', '    signed(h, maker)?;\n' + no_if('logic::num(d, 1, 8) == 0', 'DATA')),
    # ---- accept
    'accept_twice': (G, ACCEPT_PHASE, '    if st[PHASE] != OPEN && st[PHASE] != ACTIVE {' + ACCEPT_TAIL),
    'accept_a_cancelled_offer': (G, ACCEPT_PHASE, '    if st[PHASE] != OPEN && st[PHASE] != CANCELLED {' + ACCEPT_TAIL),
    'accept_not_by_the_maker': (G, '    let side = other(st[SIDE]);\n', '    let side = other(st[SIDE]);\n    if same(st, BORROWER, signer, 0, 32) {\n        return Err(Error::ACCOUNT);\n    }\n'),
    'accept_duration_signed': (G, 'num(st, DURATION, 4) as i64', 'num(st, DURATION, 4) as i32 as i64'),
    'accept_duration_two_bytes': (G, 'num(st, DURATION, 4)', 'num(st, DURATION, 2)'),
    'accept_deadline_wraps': (G, 'match now.checked_add(num(st, DURATION, 4) as i64) {', 'match Some(now.wrapping_add(num(st, DURATION, 4) as i64)) {'),
    'accept_deadline_32_bits': (G, 'put(st, DEADLINE, deadline as u64)', 'put(st, DEADLINE, deadline as u32 as u64)'),
    'accept_deadline_one_more': (G, 'put(st, DEADLINE, deadline as u64)', 'put(st, DEADLINE, deadline as u64 + 1)'),
    'accept_sol_owed_not_changed': (G, '    put(st, SOL_OWED, owed);\n', '    let _ = owed;\n'),
    'accept_collateral_always_owed_in_sol': (G, 'let owed = if st[KIND] == SOL {', 'let owed = if st[KIND] == 9 {'),
    'accept_u_not_compared': (A, U_ACCEPT, '    let stake = logic::accept'),
    'accept_without_a_signature': (A, '    signed(h, taker)?;\n', ''),
    'accept_principal_to_the_maker': (A, '&logic::key(&st, BORROWER),', '&logic::key(&st, logic::maker(&st)),'),
    'accept_no_sol_fee': (A, FEE_OUT, '    if st[KIND] == logic::SOL {\n        return Ok(());\n    }\n' + FEE_OUT),
    'accept_no_usdc_fee': (A, FEE_OUT, '    if st[KIND] == logic::USDC {\n        return Ok(());\n    }\n' + FEE_OUT),
    'accept_stale_treasury_balance': [(A, PRINCIPAL, PRINCIPAL + '    let old = h.lamports(treasury);\n'), (A, FEE_OUT, '    let fee = logic::fee(principal);\n    if st[KIND] == logic::SOL && fee > 0 {\n        is(h, treasury, &h.treasury())?;\n        h.set_lamports(l, h.lamports(l) - fee);\n        h.set_lamports(treasury, old + fee);\n        return Ok(());\n    }\n' + FEE_OUT)],
    'accept_sol_out_before_the_call': [(A, '    bring(h, &stake, taker, source, l, u)?;\n', '    if st[KIND] != logic::SOL {\n        bring(h, &stake, taker, source, l, u)?;\n    }\n'), (A, FEE_OUT, FEE_OUT + '?;\n    if st[KIND] == logic::SOL {\n        bring(h, &stake, taker, source, l, u)?;\n    }\n    Ok(())')],
    'accept_after_2030': (G, ACCEPT_PHASE, '    if now > 1_900_000_000 {\n        return Err(Error::EARLY);\n    }\n' + ACCEPT_PHASE),
    'accept_not_by_a_wallet_with_data': (A, '    signed(h, taker)?;\n', '    signed(h, taker)?;\n' + no_if('h.data_len(taker) != 0', 'ACCOUNT')),
    'accept_refuses_frozen_collateral': ask(FROZEN) + [(A, U_ACCEPT, U_CHECK + no_if('h.ask(u)', 'TOKEN') + '    let stake = logic::accept')],
    # ---- repay
    'repay_after_default': (G, REPAY_PHASE, '    if st[PHASE] != ACTIVE && st[PHASE] != DEFAULTED {' + REPAY_TAIL),
    'repay_twice': (G, REPAY_PHASE, '    if st[PHASE] != ACTIVE && st[PHASE] != REPAID {' + REPAY_TAIL),
    'repay_terms_not_compared': (G, '!same(st, TERMS, d, 1, 30) || !same(st, BORROWER', '!same(st, BORROWER'),
    'repay_borrower_31_bytes': (G, 'same(st, BORROWER, d, 31, 32)', 'same(st, BORROWER, d, 31, 31)'),
    'repay_only_the_principal': (G, 'let amount = num(st, REPAYMENT, 8);', 'let amount = num(st, PRINCIPAL, 8);'),
    'repay_at_least_the_principal': (G, 'let amount = num(st, REPAYMENT, 8);', 'let amount = num(st, REPAYMENT, 8).max(num(st, PRINCIPAL, 8));'),
    'repay_sol_not_owed': (G, '    if coin == SOL {\n        put(st, SOL_OWED, amount);\n    }\n    finish', '    finish'),
    'repay_usdc_counts_as_sol_owed': (G, '    if coin == SOL {\n        put(st, SOL_OWED, amount);\n    }\n    finish', '    put(st, SOL_OWED, amount);\n    finish'),
    'repay_u_not_compared': (A, U_REPAY, '    let payment = logic::repay'),
    'repay_u_compared_only_for_usdc': (A, U_REPAY, '    if st[KIND] == logic::USDC {\n    ' + U_CHECK + '    }\n    let payment = logic::repay'),
    'repay_without_a_signature': (A, '    signed(h, payer)?;\n', ''),
    'repay_only_by_the_borrower': (A, U_REPAY, before_repay('    is(h, payer, &logic::key(&st, BORROWER))?;\n')),
    'repay_not_by_the_lender': (A, U_REPAY, before_repay(no_if('h.key(payer) == logic::key(&st, logic::LENDER)', 'ACCOUNT'))),
    'repay_stopped_by_a_frozen_u': ask(FROZEN) + [(A, U_REPAY, before_repay(no_if('h.ask(u)', 'TOKEN')))],
    'repay_not_by_a_wallet_with_data': (A, '    signed(h, payer)?;\n', '    signed(h, payer)?;\n' + no_if('h.data_len(payer) != 0', 'ACCOUNT')),
    'repay_not_in_the_second_of_the_accept': (G, REPAY_AMOUNT, '    if now == num(st, DEADLINE, 8) as i64 - num(st, DURATION, 4) as i64 {\n        return Err(Error::EARLY);\n    }\n' + REPAY_AMOUNT),
    'late_repay_only_by_the_borrower': (A, U_REPAY, before_repay('    if h.now()? > logic::num(&st, logic::DEADLINE, 8) as i64 {\n        is(h, payer, &logic::key(&st, BORROWER))?;\n    }\n')),
    'repay_refused_after_a_rent_rise': (A, U_REPAY, before_repay(RENT_ROSE)),
    'repay_compares_the_system_slot': (A, U_REPAY, before_repay('    is(h, 4, &[0; 32])?;\n')),
    'repay_stray_usdc_counts': (A, REPAY, '    let mut payment = logic::repay(&mut st, d, h.now()?)?;\n    if payment.coin == logic::USDC {\n        payment.amount = payment.amount.saturating_sub(token(h, u)?.1);\n    }\n'),
    'repay_stray_sol_counts': (A, REPAY, '    let mut payment = logic::repay(&mut st, d, h.now()?)?;\n    if payment.coin == logic::SOL {\n        payment.amount = payment.amount.saturating_sub(h.lamports(l).saturating_sub(h.rent()?));\n    }\n'),
    # ---- cancel and claim
    'cancel_an_active_loan': (G, CANCEL_PHASE, '    if st[PHASE] != OPEN && st[PHASE] != ACTIVE {' + CANCEL_TAIL),
    'cancel_compares_31_bytes': (G, '!same(st, maker, signer, 0, 32)', '!same(st, maker, signer, 0, 31)'),
    'claim_an_offer': (G, CLAIM_PHASE, '    if st[PHASE] != ACTIVE && st[PHASE] != OPEN {' + CLAIM_TAIL),
    'claim_after_repayment': (G, CLAIM_PHASE, '    if st[PHASE] != ACTIVE && st[PHASE] != REPAID {' + CLAIM_TAIL),
    'claim_also_by_the_borrower': (G, '!same(st, LENDER, signer, 0, 32)', '!same(st, LENDER, signer, 0, 32) && !same(st, BORROWER, signer, 0, 32)'),
    'claim_one_second_early': (G, 'if now < num(st, DEADLINE, 8) as i64', 'if now + 1 < num(st, DEADLINE, 8) as i64'),
    'claim_time_unsigned': (G, 'if now < num(st, DEADLINE, 8) as i64', 'if (now as u64) < num(st, DEADLINE, 8)'),
    'cancel_or_claim_without_a_signature': (A, '    signed(h, signer)?;\n', ''),
    'cancel_or_claim_not_by_a_wallet_with_data': (A, '    signed(h, signer)?;\n', '    signed(h, signer)?;\n' + no_if('h.data_len(signer) != 0', 'ACCOUNT')),
    'cancel_or_claim_stopped_by_stray_sol': (A, IF_CANCEL, no_if('h.lamports(l) > h.rent()? + logic::num(&st, logic::SOL_OWED, 8)', 'PHASE') + IF_CANCEL),
    'cancel_or_claim_refused_after_a_rent_rise': (A, IF_CANCEL, RENT_ROSE + IF_CANCEL),
    'ended_at_not_written': (G, '    put(st, ENDED_AT, now as u64);', '    let _ = now;'),
    'clock_31_bits': (L, '.unix_timestamp)', '.unix_timestamp as i32 as i64)'),
    'clock_32_bits': (L, '.unix_timestamp)', '.unix_timestamp as u32 as i64)'),
    # ---- payouts
    'pay_out_of_an_active_loan': (G, 'phase == REPAID || phase', 'phase == ACTIVE || phase == REPAID || phase'),
    'pay_out_of_an_offer': (G, 'phase == REPAID || phase', 'phase == OPEN || phase == REPAID || phase'),
    'swap_after_repayment': (G, 'if st[PHASE] == DEFAULTED {', 'if st[PHASE] == DEFAULTED || st[PHASE] == REPAID {'),
    'pay_sol_takes_all_sol': (A, '    send_sol(h, l, receiver', '    let amount = if amount == 0 { 0 } else { h.lamports(l) - h.rent()? };\n    send_sol(h, l, receiver'),
    'pay_sol_waits_for_usdc': (G, '    let amount = num(st, SOL_OWED, 8);\n', '    if st[USDC_PAID] == 0 {\n        return Err(Error::PHASE);\n    }\n    let amount = num(st, SOL_OWED, 8);\n'),
    'pay_sol_nothing_owed_refused': (G, '    let amount = num(st, SOL_OWED, 8);\n', '    let amount = num(st, SOL_OWED, 8);\n    if amount == 0 {\n        return Err(Error::PHASE);\n    }\n'),
    'pay_usdc_waits_for_sol': (G, '    st[USDC_PAID] = 1;\n', '    if num(st, SOL_OWED, 8) != 0 {\n        return Err(Error::PHASE);\n    }\n    st[USDC_PAID] = 1;\n'),
    'pay_usdc_only_once': (G, '    st[USDC_PAID] = 1;\n', '    if st[USDC_PAID] == 1 {\n        return Err(Error::PHASE);\n    }\n    st[USDC_PAID] = 1;\n'),
    'pay_usdc_refused_after_a_rent_rise': (A, PAY_USDC, RENT_ROSE + PAY_USDC),
    'pay_usdc_only_what_is_owed': (A, '    let (_, amount) = token(h, u)?;\n', '    let most = match (st[0], st[KIND]) {\n        (logic::REPAID, 1) => logic::num(&st, logic::REPAYMENT, 8),\n        (logic::CANCELLED, _) => logic::stake(&st, st[1])?.amount,\n        _ => logic::num(&st, logic::COLLATERAL, 8),\n    };\n    let amount = token(h, u)?.1.min(most);\n'),
    'pay_usdc_u_not_compared': (A, U_CHECK + PAY_USDC, PAY_USDC),
    'pay_usdc_u_not_closed': (A, '    h.close(u, l, &st)?;\n', ''),
    'pay_usdc_deposit_of_u_to_the_receiver': (L, 'CloseAccount::new(u, l, l)', 'CloseAccount::new(u, &self.accounts[1], l)'),
    'pay_sol_ends_after_a_year': (A, PAY_SOL, PAY_SOL + A_YEAR),
    'pay_usdc_ends_after_a_year': (A, PAY_USDC, PAY_USDC + A_YEAR),
    'pay_sol_needs_a_signature': (A, PAY_SOL, PAY_SOL + '    signed(h, receiver)?;\n'),
    'zero_usdc_looks_at_the_receiver': (A, '    if amount == 0 {\n        return Ok(());\n    }\n    is(h, to, &h.ata(key))?;', '    is(h, to, &h.ata(key))?;'),
    'zero_sol_looks_at_the_receiver': (A, '    if amount == 0 {\n        return Ok(());\n    }\n    is(h, to, key)?;', '    is(h, to, key)?;'),
    'sol_not_to_an_empty_wallet': (A, SOL_OUT, before_sol('h.lamports(to) == 0')),
    'sol_fee_to_anyone': (A, SOL_OUT, '    if *key != h.treasury() {\n        is(h, to, key)?;\n    }\n    h.set_lamports(l,'),
    'usdc_fee_to_another_account_of_the_treasury': (A, '    is(h, to, &h.ata(key))?;\n', '    if *key != h.treasury() {\n        is(h, to, &h.ata(key))?;\n    }\n'),
    # ---- refund
    'refund_ends_after_a_year': (A, REFUND, A_YEAR + REFUND),
    'refund_below_the_minimum_panics': (G, '    if balance <= minimum {\n        return Ok(0);\n    }\n', ''),
    'refund_keeps_one_lamport': (G, 'Ok(balance - minimum)', 'Ok(balance - minimum - 1)'),
    'refund_of_nothing_refused': (G, '        return Ok(0);\n', '        return Err(Error::PHASE);\n'),
    'refund_below_the_new_minimum_refused': (G, '    if balance <= minimum {\n', '    if balance < minimum {\n        return Err(Error::PHASE);\n    }\n    if balance == minimum {\n'),
    'refund_keeps_the_minimum_of_u_too': (L, 'try_minimum_balance(LEN)', 'try_minimum_balance(LEN + 165)'),
    'refund_rent_never_changes': (L, 'pass(pass(Rent::get())?.try_minimum_balance(LEN))', 'Ok(661_775)'),
    'refund_needs_a_signature': (A, REFUND, '    signed(h, maker)?;\n' + REFUND),
    # ---- accounts
    'long_lists_are_cut': (L, 'crate::process_instruction, 9)', 'crate::process_instruction, 8)'),
    'create_more_accounts': (A, 'count(h, 6)?;\n    signed(h, maker)?;', more(6) + '\n    signed(h, maker)?;'),
    'accept_more_accounts': (A, 'count(h, 8)?;', more(8)),
    'repay_more_accounts': (A, 'count(h, 6)?;\n    signed(h, payer)?;', more(6) + '\n    signed(h, payer)?;'),
    'cancel_or_claim_more_accounts': (A, 'count(h, 2)?;\n    signed(h, signer)?;', more(2) + '\n    signed(h, signer)?;'),
    'pay_sol_more_accounts': (A, 'count(h, 2)?;\n    let mut st', more(2) + '\n    let mut st'),
    'pay_usdc_more_accounts': (A, 'count(h, 4)?;', more(4)),
    'refund_more_accounts': (A, 'count(h, 2)?;\n    let st', more(2) + '\n    let st'),
    'addresses_compared_by_8_bytes': (A, 'if h.key(i) != *key {', 'if h.key(i)[..8] != key[..8] {'),
    'addresses_compared_without_the_last_byte': (A, 'if h.key(i) != *key {', 'if h.key(i)[..31] != key[..31] {'),
    'system_owner_accepted': (L, OURS, OURS + ' || self.accounts[i].owned_by(&Address::new_from_array([0; 32]))'),
    'another_treasury': (L, '7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5', '7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE6'),}

# Mistakes that only this form of the program can have: a method of Host that does not do what it promises, a wrong
# place in the list of accounts, and two places in the wrong order (all are plain numbers, so it still compiles).
KEY = 'self.accounts[i].address().to_bytes()'
DATA = 'st.copy_from_slice(&pass(self.accounts[i].try_borrow())?);'
SOME = 'Some((t.owner().to_bytes(), t.amount()))'
FROM_VIEW = TOKEN + 'ok()?;'
UNCHECKED = 'let data = self.accounts[i].try_borrow().ok()?;\n        let t = unsafe { TokenAccount::from_bytes_unchecked(&data) };'
LOAN_SEEDS = '&[b"loan", maker, &id.to_le_bytes()]'
ATA_SEEDS = '[owner, pinocchio_token::ID.as_ref(), MINT.as_ref()]'
SIGN = '.invoke_signed(&[Signer::from(&seeds(st))])'
MAKE = 'pass(pass(create)?' + SIGN + ')'
SOL_IN = 'let (from, to) = (&self.accounts[from], &self.accounts[l]);'
SOL_CALL = 'pass(SolTransfer { from, to, lamports }.invoke())'
USDC_CALL = 'pass(UsdcTransfer::new(&a[from], &a[u], &a[signer], amount).invoke())'
OUT = 'UsdcTransfer::new(&a[u], &a[to], &a[l], amount)'
OUT_CALL = 'pass(transfer' + SIGN + ')'
CLOSE = 'pass(CloseAccount::new(u, l, l)' + SIGN + ')'
SAVE = 'pass(self.accounts[l].try_borrow_mut())?.copy_from_slice(st);'
SET = 'self.accounts[i].set_lamports(x)'
CREATE_AT = 'let (maker, l, u, source) = (0, 1, 2, 3);'
ACCEPT_AT = 'let (taker, l, u, source, borrower, treasury) = (0, 1, 2, 3, 4, 5);'
REPAY_AT = 'let (payer, l, u, source) = (0, 1, 2, 3);'
SENDS_USDC = '    send_usdc(h, &st, l, u, receiver, &logic::key(&st, to), amount)?;\n'
NEW = {
    # ---- the methods of Host, in their order
    'host_count_at_most_eight': (L, 'self.accounts.len()', 'self.accounts.len().min(8)'),
    'host_key_of_the_first_account': (L, KEY, KEY.replace('[i]', '[0]')),
    'host_key_is_the_owner': (L, KEY, 'self.accounts[i].owner().to_bytes()'),
    'host_is_signer_or_writable': (L, 'self.accounts[i].is_signer()', 'self.accounts[i].is_signer() || self.accounts[i].is_writable()'),
    'host_is_ours_always': (L, OURS, 'true'),
    'host_is_ours_by_8_bytes': (L, OURS, 'self.accounts[i].owner().as_ref()[..8] == self.program.as_ref()[..8]'),
    'host_is_ours_for_every_program': (L, OURS, '!self.accounts[i].owned_by(&Address::new_from_array([0; 32]))'),
    'host_data_len_always_right': (L, 'self.accounts[i].data_len()', 'LEN'),
    'host_longer_data_is_cut': [(L, 'self.accounts[i].data_len()', 'self.accounts[i].data_len().min(LEN)'), (L, DATA, 'st.copy_from_slice(&pass(self.accounts[i].try_borrow())?[..LEN]);')],
    'host_data_of_the_second_account': (L, DATA, DATA.replace('[i]', '[1]')),
    'host_data_without_the_last_byte': (L, DATA, 'st[..128].copy_from_slice(&pass(self.accounts[i].try_borrow())?[..128]);'),
    'host_token_of_any_program': (L, 'let t = ' + FROM_VIEW, 'if self.accounts[i].data_len() != 165 {\n            return None;\n        }\n        ' + UNCHECKED),
    'host_token_of_any_length': (L, 'let t = ' + FROM_VIEW, 'if !self.accounts[i].owned_by(&pinocchio_token::ID) || self.accounts[i].data_len() < 72 {\n            return None;\n        }\n        ' + UNCHECKED),
    'host_token_missing_is_empty': (L, 'let t = ' + FROM_VIEW, 'let Ok(t) = TokenAccount::from_account_view(&self.accounts[i]) else {\n            return Some((self.key(i), 0));\n        };'),
    'host_token_owner_is_the_mint': (L, SOME, 'Some((t.mint().to_bytes(), t.amount()))'),
    'host_token_owner_is_the_delegate': (L, SOME, 'Some((t.delegate().unwrap_or(t.owner()).to_bytes(), t.amount()))'),
    'host_token_amount_is_the_allowance': (L, SOME, 'Some((t.owner().to_bytes(), t.delegated_amount()))'),
    'host_token_frozen_is_none': (L, SOME, 'if t.is_frozen() {\n            return None;\n        }\n        ' + SOME),
    'host_lamports_of_the_first_account': (L, 'self.accounts[i].lamports()', 'self.accounts[0].lamports()'),
    'host_loan_address_without_the_id': (L, LOAN_SEEDS, '&[b"loan", maker]'),
    'host_loan_address_id_big_endian': (L, LOAN_SEEDS, '&[b"loan", maker, &id.to_be_bytes()]'),
    'host_loan_address_bump_is_255': (L, '(key.to_bytes(), bump)', '(key.to_bytes(), bump | 255)'),
    'host_ata_mint_before_program': (L, ATA_SEEDS, '[owner, MINT.as_ref(), pinocchio_token::ID.as_ref()]'),
    'host_ata_without_the_mint': (L, ATA_SEEDS, '[owner, pinocchio_token::ID.as_ref()]'),
    'host_ata_of_this_program': (L, '&ATA_PROGRAM)', 'self.program)'),
    'host_treasury_is_its_usdc_account': (L, 'TREASURY.to_bytes()', 'self.ata(&TREASURY.to_bytes())'),
    'host_now_is_the_slot': (L, 'pass(Clock::get())?.unix_timestamp', 'pass(Clock::get())?.slot as i64'),
    'host_now_is_the_start_of_the_epoch': (L, '.unix_timestamp)', '.epoch_start_timestamp)'),
    'host_rent_of_no_data': (L, 'try_minimum_balance(LEN)', 'try_minimum_balance(0)'),
    'host_create_loan_one_byte_less': (L, 'LEN as u64', 'LEN as u64 - 1'),
    'host_create_loan_one_byte_more': (L, 'LEN as u64', 'LEN as u64 + 1'),
    'host_create_loan_for_the_token_program': (L, '            self.program,\n            None', '            &pinocchio_token::ID,\n            None'),
    'host_create_loan_not_signed': (L, MAKE, '{\n            let _ = st;\n            pass(pass(create)?.invoke())\n        }'),
    'host_sol_in_not_sent': (L, SOL_CALL, '{\n            let _ = SolTransfer { from, to, lamports };\n            Ok(())\n        }'),
    'host_sol_in_turned_round': (L, SOL_IN, 'let (to, from) = (&self.accounts[from], &self.accounts[l]);'),
    'host_sol_in_to_the_usdc_account': (L, SOL_IN, 'let (from, to) = (&self.accounts[from], &self.accounts[l + 1]);'),
    'host_usdc_in_not_sent': (L, USDC_CALL, '{\n            let _ = UsdcTransfer::new(&a[from], &a[u], &a[signer], amount);\n            Ok(())\n        }'),
    'host_usdc_in_turned_round': (L, USDC_CALL, USDC_CALL.replace('&a[from], &a[u]', '&a[u], &a[from]')),
    'host_usdc_in_signed_by_the_loan': (L, USDC_CALL, USDC_CALL.replace('&a[signer]', '&a[1]')),
    'host_usdc_out_not_sent': (L, OUT_CALL, '{\n            let _ = (transfer, st);\n            Ok(())\n        }'),
    'host_usdc_out_not_signed': (L, OUT_CALL, '{\n            let _ = st;\n            pass(transfer.invoke())\n        }'),
    'host_usdc_out_turned_round': (L, OUT, 'UsdcTransfer::new(&a[to], &a[u], &a[l], amount)'),
    'host_usdc_out_to_itself': (L, OUT, '{\n            let _ = to;\n            UsdcTransfer::new(&a[u], &a[u], &a[l], amount)\n        }'),
    'host_close_not_signed': (L, CLOSE, '{\n            let _ = st;\n            pass(CloseAccount::new(u, l, l).invoke())\n        }'),
    'host_close_not_done': (L, CLOSE, '{\n            let _ = (CloseAccount::new(u, l, l), st);\n            Ok(())\n        }'),
    'host_close_the_receiver': (L, 'let (u, l) = (&self.accounts[u], &self.accounts[l]);', 'let (u, l) = (&self.accounts[u - 1], &self.accounts[l]);'),
    'host_save_not_done': (L, SAVE, 'let _ = (l, st);'),
    'host_save_without_the_last_byte': (L, SAVE, 'pass(self.accounts[l].try_borrow_mut())?[..128].copy_from_slice(&st[..128]);'),
    'host_save_to_the_second_account': (L, SAVE, '{\n            let _ = l;\n            pass(self.accounts[1].try_borrow_mut())?.copy_from_slice(st)\n        }'),
    'host_set_lamports_not_done': (L, SET, 'let _ = (i, x);'),
    'host_set_lamports_adds': (L, SET, 'self.accounts[i].set_lamports(self.accounts[i].lamports() + x)'),
    'host_set_lamports_only_takes': (L, SET, 'if x < self.accounts[i].lamports() {\n            ' + SET + '\n        }'),
    'host_set_lamports_only_gives': (L, SET, 'if x > self.accounts[i].lamports() {\n            ' + SET + '\n        }'),
    # ---- the rest of lib.rs
    'seeds_of_the_borrower': (L, 'let maker = logic::maker(st);', 'let maker = logic::BORROWER;'),
    'seeds_of_the_lender': (L, 'let maker = logic::maker(st);', 'let maker = logic::LENDER;'),
    'seeds_id_seven_bytes': (L, '&st[ID..ID + 8]', '&st[ID..ID + 7]'),
    'seeds_bump_from_the_next_byte': (L, '&st[BUMP..BUMP + 1]', '&st[BUMP + 1..BUMP + 2]'),
    'all_errors_swallowed': (L, 'actions::run(&mut Call { program, accounts }, data).map_err(|e| ProgramError::from(e.0))', 'let _ = actions::run(&mut Call { program, accounts }, data);\n    Ok(())'),
    # ---- places in actions.rs
    'place_create_source_is_u': (A, CREATE_AT, 'let (maker, l, u, source) = (0, 1, 2, 2);'),
    'place_create_l_and_u_swapped': (A, CREATE_AT, 'let (maker, l, u, source) = (0, 2, 1, 3);'),
    'place_accept_source_is_u': (A, ACCEPT_AT, ACCEPT_AT.replace('1, 2, 3', '1, 2, 2')),
    'place_accept_borrower_and_treasury_swapped': (A, ACCEPT_AT, ACCEPT_AT.replace('4, 5', '5, 4')),
    'place_accept_treasury_is_the_borrower': (A, ACCEPT_AT, ACCEPT_AT.replace('4, 5', '4, 4')),
    'place_accept_taker_is_the_borrower': (A, ACCEPT_AT, ACCEPT_AT.replace('(0,', '(4,')),
    'place_repay_source_is_u': (A, REPAY_AT, 'let (payer, l, u, source) = (0, 1, 2, 2);'),
    'place_repay_payer_is_the_source': (A, REPAY_AT, 'let (payer, l, u, source) = (3, 1, 2, 3);'),
    'place_cancel_or_claim_swapped': (A, 'let (signer, l) = (0, 1);', 'let (signer, l) = (1, 0);'),
    'place_pay_sol_swapped': (A, 'let (l, receiver) = (0, 1);', 'let (l, receiver) = (1, 0);'),
    'place_pay_sol_receiver_is_l': (A, 'let (l, receiver) = (0, 1);', 'let (l, receiver) = (0, 0);'),
    'place_pay_usdc_receiver_and_u_swapped': (A, 'let (l, receiver, u) = (0, 1, 2);', 'let (l, receiver, u) = (0, 2, 1);'),
    'place_refund_swapped': (A, 'let (l, maker) = (0, 1);', 'let (l, maker) = (1, 0);'),
    'place_refund_maker_is_l': (A, 'let (l, maker) = (0, 1);', 'let (l, maker) = (0, 0);'),
    # ---- the order of the arguments
    'args_create_loan': (A, 'h.create_loan(maker, l, &st)', 'h.create_loan(l, maker, &st)'),
    'args_accept_bring_l_and_u': (A, 'bring(h, &stake, taker, source, l, u)', 'bring(h, &stake, taker, source, u, l)'),
    'args_repay_bring_l_and_u': (A, 'bring(h, &payment, payer, source, l, u)', 'bring(h, &payment, payer, source, u, l)'),
    'args_usdc_in_u_and_signer': (A, USDC_IN, '        h.usdc_in(source, signer, u, p.amount)'),
    'args_usdc_in_source_and_signer': (A, USDC_IN, '        h.usdc_in(signer, u, source, p.amount)'),
    'args_usdc_out_to_and_l': (A, 'h.usdc_out(u, to, l, amount, st)', 'h.usdc_out(u, l, to, amount, st)'),
    'args_close': (A, 'h.close(u, l, &st)', 'h.close(l, u, &st)'),
    'args_usdc_account': (A, 'is(h, u, &h.ata(&h.key(l)))', 'is(h, l, &h.ata(&h.key(u)))'),
    'args_send_sol': (A, 'send_sol(h, l, receiver, &logic::key(&st, to), amount)', 'send_sol(h, receiver, l, &logic::key(&st, to), amount)'),
    'args_fee_and_principal': (A, FEE_OUT, FEE_OUT.replace('logic::fee(principal)', 'principal')),
    # ---- what is done in which order, or not at all
    'send_sol_takes_nothing_from_l': (A, '    h.set_lamports(l, logic::sub(h.lamports(l), amount)?);\n', '    let _ = l;\n'),
    'create_saves_before_the_account_exists': [(A, '    h.create_loan(maker, l, &st)?;\n', '    h.save(l, &st)?;\n    h.create_loan(maker, l, &st)?;\n'), (A, 'maker, source, l, u)?;\n    h.save(l, &st)\n', 'maker, source, l, u)\n')],
    'accept_not_saved': (A, 'taker, source, l, u)?;\n    h.save(l, &st)?;\n', 'taker, source, l, u)?;\n'),
    'repay_not_saved': (A, 'payer, source, l, u)?;\n    h.save(l, &st)\n', 'payer, source, l, u)\n'),
    'cancel_and_claim_not_saved': (A, '        logic::claim(&mut st, &h.key(signer), h.now()?)?;\n    }\n    h.save(l, &st)\n', '        logic::claim(&mut st, &h.key(signer), h.now()?)?;\n    }\n    Ok(())\n'),
    'pay_sol_not_saved': (A, PAY_SOL + '    h.save(l, &st)?;\n', PAY_SOL),
    'pay_usdc_not_saved': (A, '    h.close(u, l, &st)?;\n    h.save(l, &st)\n', '    h.close(u, l, &st)\n'),
    'pay_usdc_closed_before_it_is_sent': [(A, SENDS_USDC, ''), (A, '    h.close(u, l, &st)?;\n', '    h.close(u, l, &st)?;\n' + SENDS_USDC)],
    'pay_out_coins_swapped': (A, 'if coin == logic::SOL {', 'if coin == logic::USDC {'),
    'pay_out_coin_is_the_action': (A, 'pay_out(h, d[1])', 'pay_out(h, d[0])'),
    'send_looks_at_the_side': (A, 'if st[KIND] == logic::SOL {', 'if st[logic::SIDE] == logic::SOL {'),
}

# Changes for which we expect no difference in any real loan (please doubt it). Some tests still object to some of them:
# slots.rs in records that no call can write, compiled.rs and strange.rs with SOL that was put there by force, and
# cpi.rs because a loan that is not marked writable is then refused with another error.
BRING_SAVE = [(A, f'    bring(h, &{x}, {who}, source, l, u)?;\n    h.save(l, &st){end}\n', f'    h.save(l, &st)?;\n    bring(h, &{x}, {who}, source, l, u){end}\n')
              for x, who, end in [('stake', 'maker', ''), ('stake', 'taker', '?;'), ('payment', 'payer', '')]]
SEND_BORROWER = '    send(\n        h,\n        &st,\n        l,\n        u,\n        borrower,\n        &logic::key(&st, BORROWER),\n        principal,\n    )'
SAME = {
    # Both keys are the maker after a cancel, and while the offer is open.
    'same_swap_after_cancel': (G, 'if st[PHASE] == DEFAULTED {', 'if st[PHASE] == DEFAULTED || st[PHASE] == CANCELLED {'),
    'same_cancel_by_borrower_or_lender': (G, '!same(st, maker, signer, 0, 32)', 'maker > 0 && !same(st, BORROWER, signer, 0, 32) && !same(st, LENDER, signer, 0, 32)'),
    # Both ways give 0 when they are equal.
    'same_refund_balance_below_minimum': (G, 'balance <= minimum', 'balance < minimum'),
    # sol_owed is 0 in every active loan of SOL.
    'same_repay_adds_to_sol_owed': (G, REPAY_AMOUNT + '\n    if coin == SOL {\n        put(st, SOL_OWED, amount);', REPAY_AMOUNT + '\n    if coin == SOL {\n        let owed = num(st, SOL_OWED, 8);\n        put(st, SOL_OWED, owed + amount);'),
    # usdc_paid is only ever set in a final phase.
    'same_refund_without_ended': (G, '    ended(st)?;\n    if num(', '    if num('),
    # L always holds sol_owed, and all SOL together fits in 64 bits.
    'same_send_sol_unchecked': [(A, 'logic::sub(h.lamports(l), amount)?', 'h.lamports(l).wrapping_sub(amount)'), (A, 'logic::add(h.lamports(to), amount)?', 'h.lamports(to).wrapping_add(amount)')],
    # The receiver is never L itself: a party has signed, and the seeds of L sign only for the System and Token programs.
    'same_send_sol_reads_both_balances_first': (A, '    h.set_lamports(l, logic::sub(h.lamports(l), amount)?);\n    h.set_lamports(to, logic::add(h.lamports(to), amount)?);\n', '    let (a, b) = (h.lamports(l), h.lamports(to));\n    h.set_lamports(l, logic::sub(a, amount)?);\n    h.set_lamports(to, logic::add(b, amount)?);\n'),
    # All happens or nothing. Only the network's own error can be another one, for a loan that is not writable.
    'same_save_before_the_calls': BRING_SAVE + [(A, SENDS_USDC, '    h.save(l, &st)?;\n' + SENDS_USDC), (A, '    h.close(u, l, &st)?;\n    h.save(l, &st)\n', '    h.close(u, l, &st)\n')],
    'same_fee_before_the_principal': [(A, SEND_BORROWER + '?;\n', ''), (A, FEE_OUT, FEE_OUT + '?;\n' + SEND_BORROWER)],
    # The design promises no order of the checks.
    'same_signature_checked_last': (A, '    signed(h, taker)?;\n    let mut st = load(h, l)?;\n    usdc_account(h, u, l)?;\n', '    let mut st = load(h, l)?;\n    usdc_account(h, u, l)?;\n    signed(h, taker)?;\n'),
    # A failed call to another program ends the transaction; the caller never sees its error.
    'same_errors_of_calls_swallowed': [(L, MAKE, 'let _ = pass(create)?' + SIGN + ';\n        Ok(())'), (L, SOL_CALL, 'let _ = SolTransfer { from, to, lamports }.invoke();\n        Ok(())'),
        (L, USDC_CALL, 'let _ = UsdcTransfer::new(&a[from], &a[u], &a[signer], amount).invoke();\n        Ok(())'), (L, OUT_CALL, 'let _ = transfer' + SIGN + ';\n        Ok(())'), (L, CLOSE, 'let _ = CloseAccount::new(u, l, l)' + SIGN + ';\n        Ok(())')],
    # Only the rent can give the program an error of others: when the price is so high that Solana's library cannot
    # calculate it. Then no transaction gets as far as a program: the fee payer is checked first with the same library.
    'same_host_rent_error_is_zero': (L, 'pass(pass(Rent::get())?.try_minimum_balance(LEN))', 'Ok(pass(Rent::get())?.try_minimum_balance(LEN).unwrap_or(0))'),
    'same_errors_of_others_become_102': (L, 'Error(e.into())', '{\n        let _ = e;\n        Error::ACCOUNT\n    }'),
    'same_errors_cut_to_32_bits': (L, 'ProgramError::from(e.0)', 'ProgramError::Custom(e.0 as u32)'),
    # Nothing keeps an account borrowed, so borrowing cannot fail.
    'same_errors_of_borrowing_swallowed': [(L, DATA, 'if let Ok(x) = self.accounts[i].try_borrow() {\n            st.copy_from_slice(&x)\n        }'), (L, SAVE, 'if let Ok(mut x) = self.accounts[l].try_borrow_mut() {\n            x.copy_from_slice(st)\n        }')],
    # Every action asks for the signature of the first account only.
    'same_is_signer_of_the_first': (L, 'self.accounts[i].is_signer()', 'self.accounts[i.min(0)].is_signer()'),
}
EVERY = {**BUGS, **NEW, **SAME}

def swap(root, change):
    file, old, new = change
    path = root / file
    text = path.read_text()
    assert text.count(old) == 1, (file, old, text.count(old))
    path.write_text(text.replace(old, new))

def tests(to):
    """Builds the test files once and copies them to `to`. They read the program that LOAN_PROGRAM names."""
    out = subprocess.run(['nice', 'cargo', 'test', '--offline', '-j', '2', '--no-run'], cwd=HERE, capture_output=True, text=True)
    assert out.returncode == 0, out.stderr
    path = {l.split()[1]: l.split('(')[1].rstrip(')') for l in out.stderr.splitlines() if 'Executable tests/' in l}
    return {name: shutil.copy(HERE / path[f'tests/{name}.rs'], to / name) for name in QUICK + SLOW}

def build(name, work):
    """The program with the mistake `name`, or unchanged. Every file gets a new time, so cargo builds it again."""
    root = work / 'program'
    shutil.rmtree(root, ignore_errors=True)
    shutil.copytree(PROGRAM, root, ignore=shutil.ignore_patterns('target'), copy_function=shutil.copyfile)
    change = EVERY.get(name, [])
    for c in change if isinstance(change, list) else [change]:
        swap(root, c)
    out = work / 'so' / name
    shutil.rmtree(out, ignore_errors=True)
    p = subprocess.run(['nice', 'cargo', 'build-sbf', '--arch', 'v3', '--tools-version', 'v1.56', '-j', '2', '--sbf-out-dir', str(out), '--', '--offline', '--features', 'devnet'],
                       cwd=root, env={**os.environ, 'CARGO_TARGET_DIR': str(work / 'target')}, capture_output=True, text=True)
    file = out / 'solo_loan.so'
    assert p.returncode == 0 and file.exists(), f'{name} does not build\n{p.stderr[-3000:]}'
    return file

def one(exe, args, program, log):
    """The failed tests of one run, and why it does not count if it ended in another way."""
    env = {**os.environ, 'LOAN_PROGRAM': str(program), 'LOAN_TRACES': os.environ.get('LOAN_TRACES', '400')}
    start = time.time()
    with open(log, 'w') as f:
        p = subprocess.Popen(['nice', exe, '--test-threads=2', *args], cwd=HERE, env=env, stdout=f, stderr=subprocess.STDOUT)
        while p.poll() is None:
            time.sleep(0.2)
            size = subprocess.run(['ps', '-o', 'rss=', '-p', str(p.pid)], capture_output=True, text=True).stdout.strip()
            if int(size or 0) > 3_000_000 or time.time() - start > 1200:
                p.kill()
                p.wait()
                return [], 'stopped at 3 GB' if int(size or 0) > 3_000_000 else 'stopped after 20 minutes'
    text = log.read_text(errors='replace')
    failed = re.findall(r'^test (\S+) \.\.\. .*?FAILED$', text, re.M) or re.findall(r'^    (\w+)$', text.split('\nfailures:\n')[-1], re.M)
    if p.returncode == 0 and re.search(r'^test result: ok\. [1-9]', text, re.M):
        return [], ''
    if failed and re.search(r'^test result: FAILED', text, re.M):
        return sorted(set(failed)), ''
    return [], f'ended with {p.returncode}'

def run(name, exe, program, log):
    odd = []
    for i, args in enumerate(RUNS.get(name, [[]])):
        failed, other = one(exe, args, program, log.with_suffix(f'.{i}.log'))
        odd += [other] if other else []
        if failed:
            return failed, odd
    return [], odd

def check(name, file, exes, logs, everything):
    """One line for the table: who noticed `name`."""
    found, odd = {}, {}
    logs.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(2) as two:
        for group in [QUICK, SLOW]:
            for f, r in zip(group, two.map(lambda f: run(f, exes[f], file, logs / f'{f}.log'), group)):
                found[f], odd[f] = r
            if not everything and sum(bool(x) for x in found.values()) >= 2:
                break
    by = [f'{f} ({len(x)}: {x[0]})' for f, x in found.items() if x]
    strange = [f'{f} {", ".join(x)}' for f, x in odd.items() if x]
    word = 'NOTICED ' if by else 'odd     ' if strange else 'SURVIVED'
    return f"{word} {name:44} | {', '.join(by) or '-'}" + (' | slow files not run' if 'slots' not in found else ' | all files run') + (f" | {'; '.join(strange)}" if strange else '')

def main():
    names = sys.argv[1:] or [*BUGS, *NEW]
    if names[0] == 'same':
        names[:1] = SAME
    work = pathlib.Path(os.environ.get('PLANT_DIR') or tempfile.mkdtemp()).resolve()
    work.mkdir(parents=True, exist_ok=True)
    results = work / 'results.txt'
    done = {l.split()[1]: l for l in results.read_text().splitlines()} if results.exists() else {}
    exes = tests(work)
    control = build('control', work)
    same = hashlib.sha256(control.read_bytes()).hexdigest()
    print('unchanged program', same, flush=True)
    if 'control' not in done:
        line = check('control', control, exes, work / 'logs' / 'control', True)
        assert line.startswith('SURVIVED'), 'the unchanged program fails, so nothing is proved: ' + line
        line = line.replace('SURVIVED', 'PASSES  ')
        results.open('a').write(line + '\n')
        print(line, flush=True)
    # The next mistake is built while this one is tested.
    todo = [n for n in names if n not in done]
    with concurrent.futures.ThreadPoolExecutor(1) as builder:
        files = {}
        for i, name in enumerate(todo):
            for n in todo[i:i + 2]:
                files[n] = files.get(n) or builder.submit(build, n, work)
            file = files[name].result()
            line = check(name, file, exes, work / 'logs' / name, name in SAME)
            if hashlib.sha256(file.read_bytes()).hexdigest() == same:
                line += ' | the same file as the unchanged program'
            results.open('a').write(line + '\n')
            print(line, flush=True)
            done[name] = line
            shutil.rmtree(file.parent)
    left = [n for n in names if not done[n].startswith('NOTICED')]
    print(f'{len(names)} planted, not noticed: {left}')
    return bool(left) and not set(names) <= set(SAME)

if __name__ == '__main__':
    sys.exit(main())
