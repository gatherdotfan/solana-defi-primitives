"""Small wrong changes of the printed samples. Each one must compile and then be noticed by the tests.

    ./run.sh && python3 -I mutate.py [PART PARTS]     on p-token 1.0.0; parts can run at the same time
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys

G = pathlib.Path(__file__).resolve().parent
OUT = G / "target/guide"
GOOD = (OUT / "guide.rs").read_text()
K, N = (int(x) for x in sys.argv[1:3]) if len(sys.argv) > 2 else (0, 1)  # part K of N
M = G.parent / f"target/guide-mutant-{K}/guide"
# name, sample, printed text, wrong text, which one if it stands more than once in that sample
LIST = [
    ("nothing changed (control)", 0, "", "", 0),
    ("create: L and U swapped", 4, "writable(l),\n            writable(ata(&l)),", "writable(ata(&l)),\n            writable(l),", 0),
    ("make_offer: U made for the maker", 4, "create_ata(maker, l)", "create_ata(maker, maker)", 0),
    ("terms: C and R swapped", 4, "b[10..18].copy_from_slice(&c.", "b[10..18].copy_from_slice(&r.", 0),
    ("terms: side and kind swapped", 4, "b[0] = side;\n    b[1] = kind;", "b[1] = side;\n    b[0] = kind;", 0),
    ("id big-endian in the seeds", 1, "&id.to_le_bytes()", "&id.to_be_bytes()", 0),
    ("create_ata: not idempotent", 1, "data: vec![1]", "data: vec![0]", 0),
    ("read_loan: deadline from offset 39", 2, "bytes(data, 31)", "bytes(data, 39)", 0),
    ("read_loan: sol_owed from offset 119", 2, "bytes(data, 120)", "bytes(data, 119)", 0),
    ("read_loan: borrower and lender swapped", 2, "borrower: Address::new_from_array(bytes(data, 47)),\n        lender: Address::new_from_array(bytes(data, 79))", "borrower: Address::new_from_array(bytes(data, 79)),\n        lender: Address::new_from_array(bytes(data, 47))", 0),
    ("read_loan: phase 0 accepted", 2, "(1..=5)", "(0..=5)", 0),
    ("read_loan: owner not checked", 2, "owner != &LOAN_PROGRAM || ", "", 0),
    ("fee rounded down", 3, " + u64::from(principal % 100 != 0)", "", 0),
    ("fee always one more", 3, "u64::from(principal % 100 != 0)", "1", 0),
    ("receiver: repaid, principal coin to the borrower", 3, "3 if is_principal_coin => Some(loan.lender)", "3 if is_principal_coin => Some(loan.borrower)", 0),
    ("receiver: default as if repaid", 3, "4 if is_principal_coin => Some(loan.borrower),\n        4 => Some(loan.lender)", "4 if is_principal_coin => Some(loan.lender),\n        4 => Some(loan.borrower)", 0),
    ("owed_at_end: cancelled lender without the fee", 3, "loan.principal + fee(loan.principal)", "loan.principal", 0),
    ("owed_at_end: P instead of R", 3, "=> loan.repayment", "=> loan.principal", 0),
    ("is_paid: coins swapped", 3, "coin == SOL", "coin == USDC", 0),
    ("accept: borrower and treasury swapped", 5, "receiving(borrower), // the maker if side = 0, the taker if side = 1\n            receiving(TREASURY)", "receiving(TREASURY),\n            receiving(borrower)", 0),
    ("accept: always the wallet", 5, "if kind == SOL { key }", "if kind <= USDC { key }", 0),
    ("repay: the payer as the borrower", 6, "data.extend(borrower.as_ref())", "data.extend(payer.as_ref())", 0),
    ("cancel_or_claim: L first", 7, "vec![AccountMeta::new_readonly(who, true), writable(l)]", "vec![writable(l), AccountMeta::new_readonly(who, true)]", 0),
    ("pay_out: U before the receiver", 8, "writable(ata(&receiver)), writable(ata(&l))", "writable(ata(&l)), writable(ata(&receiver))", 0),
    ("end: the taker gets the refund", 8, "if loan.side == 0 { loan.borrower } else { loan.lender }", "if loan.side == 1 { loan.borrower } else { loan.lender }", 0),
    ("end: refund before the SOL payout", 8, "    list.push(pay_out(l, SOL, sol_to));\n    list.push(refund(l, maker));", "    list.push(refund(l, maker));\n    list.push(pay_out(l, SOL, sol_to));", 0),
    ("end: no account made for the receiver", 8, "        list.push(create_ata(payer, usdc_to));\n", "", 0),
    ("end: usdc_paid ignored", 8, "if !loan.usdc_paid", "if true", 0),
    ("CPI: U and the source swapped", 9, "InstructionAccount::writable(u.address()),\n        InstructionAccount::writable(source.address())", "InstructionAccount::writable(source.address()),\n        InstructionAccount::writable(u.address())", 0),
    ("CPI: the hand does not sign", 9, "writable_signer(hand", "writable(hand", 0),
    ("CPI: L as the borrower", 9, "data[31..].copy_from_slice(hand", "data[31..].copy_from_slice(l", 0),
    ("CPI: the USDC source is not checked", 9, " || source.address() != own_usdc", "", 0),
    ("CPI: the loan is not checked", 9, "l.address() != own_loan || ", "", 0),
    ("CPI: the caller chooses the program", 9, "program_id: &LOAN_PROGRAM", "program_id: _loan_program.address()", 0),
    ("CPI: action 4", 9, "data[0] = 3", "data[0] = 4", 0),
    ("settle: principal booked at every call", 10, "        entry.principal_booked = true;\n", "", 0),
    ("settle: principal also after a cancel", 10, "2 | 3 | 4", "2 | 3 | 4 | 5", 0),
    ("settle: principal only while it runs", 10, "2 | 3 | 4)", "2)", 0),
    ("settle: the end booked at every call", 10, "            entry.end_booked[coin as usize] = true;\n", "", 0),
    ("settle: booked before the payout", 10, "if is_paid(loan, coin)", "if true", 0),
    ("settle: no look at the receiver", 10, "receiver(loan, coin) != Some(*me) || ", "", 0),
    ("settle: one mark for both coins", 10, "entry.end_booked[coin as usize]", "entry.end_booked[0]", -1),
]

shutil.rmtree(M, ignore_errors=True)
M.parent.mkdir(parents=True, exist_ok=True)
subprocess.run(["cp", "-Rcp", G, M], check=True)
# the copy stands two folders deeper
toml = M / "Cargo.toml"
toml.write_text(toml.read_text().replace('path = ".."', f'path = "{G.parent}"'))
out = M / "gen"
out.mkdir()
shutil.copy(OUT / "example_terms.txt", out)
parts = re.split(r"(?m)^(?=// ---- sample )", GOOD)
assert len(parts) == 11 and parts[0] == ""
env = dict(os.environ, GUIDE_RS=str(out / "guide.rs"), OUT=str(out), CRATE=str(M))
bad = caught = 0
for n, (name, sample, a, b, mode) in enumerate(LIST):
    if n % N != K and n != 0:
        continue
    new = list(parts)
    if sample:
        count = new[sample].count(a)
        assert count == 1 or (mode == -1 and count > 1), f"{name}: stands {count} times"
        new[sample] = new[sample].replace(a, b)
    (out / "guide.rs").write_text("".join(new))
    hand = G / "hand/target/deploy/hand.so"
    if sample == 9:
        r = subprocess.run(["nice", "-n", "15", "cargo", "build-sbf", "--arch", "v3", "--tools-version", "v1.56", "--offline", "--", "-j", "2"], cwd=M / "hand", env=env, capture_output=True, text=True)
        assert "Finished" in r.stderr + r.stdout and r.returncode == 0, name + "\n" + r.stderr
        new_hand = M / "hand/target/deploy/hand.so"
        assert new_hand.read_bytes() != hand.read_bytes(), name + ": the program did not change"
        hand = new_hand
    subprocess.run([G / "run.sh", "one", f"mutant-{n:02}", "p-token-1.0.0.so"], env=dict(env, HAND_PROGRAM=str(hand)), capture_output=True)
    log = (out / f"mutant-{n:02}.log").read_text()
    result = re.findall(r"(?m)^test result: .*?(\d+) passed; (\d+) failed", log)
    if not result:
        verdict = "DID NOT RUN"
        bad += 1
    else:
        failed = sorted(set(re.findall(r"(?m)^    (\w+)$", log.split("\nfailures:\n")[-1]))) if int(result[0][1]) else []
        verdict = f"{result[0][0]} passed, {result[0][1]} failed {' '.join(failed)}"
        ok = (int(result[0][1]) > 0) == (sample > 0)
        caught += ok and sample > 0
        bad += not ok
        verdict = ("ok      " if ok else "MISSED  ") + verdict
    print(f"{n:2} sample {sample:2} {name}: {verdict}", flush=True)
print(f"{caught} of {len(LIST) - 1} wrong changes noticed, {bad} problems")
