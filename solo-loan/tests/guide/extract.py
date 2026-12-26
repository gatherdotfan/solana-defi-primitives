"""Takes every Rust sample out of the guide, in order and unchanged, into one generated file.

    python3 -I extract.py GUIDE.md OUT_DIR

Only the three `todo!` constants of the first sample are filled in. The script stops if the guide
does not have exactly the expected samples.

OUT_DIR/guide.rs           all samples, one after the other. The tests and the program use this file
OUT_DIR/block-NN.rs        the same text, one file per sample (only to compile a part of it alone)
OUT_DIR/example_terms.txt  the bytes printed below "The terms of the example in section 1"
"""
import pathlib
import re
import sys

BLOCKS = 10
VALUES = {  # LOAN_PROGRAM: where the test bench puts the program. The others: devnet, as in section 2.
    "LOAN_PROGRAM": 'Address::new_from_array(*b"0123456789abcdefghijklmnopqrstuv")',
    "TREASURY": 'Address::from_str_const("7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5")',
    "MINT": 'Address::from_str_const("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU")',
}


def need(ok, why):
    if not ok:
        sys.exit("extract.py: " + why)


guide, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
text = guide.read_text()
blocks, block, start, plain = [], None, 0, False
for number, line in enumerate(text.split("\n"), 1):
    if block is not None:
        if line == "```":
            blocks.append((start, "\n".join(block) + "\n"))
            block = None
        else:
            block.append(line)
    elif plain:
        plain = line != "```"
    elif line.lstrip().startswith("```"):
        need(line in ("```rust", "```text"), f"line {number}: unknown kind of block {line!r}")
        if line == "```rust":
            block, start = [], number + 1
        else:
            plain = True
need(block is None and not plain, "a block is not closed")
need(len(blocks) == BLOCKS, f"{len(blocks)} Rust samples, expected {BLOCKS}")

code = "".join(b for _, b in blocks)
need(code.count("todo!") == len(VALUES), f"{code.count('todo!')} todo!, expected {len(VALUES)}")
done = []
for start, b in blocks:
    for name, value in VALUES.items():
        b, n = re.subn(rf'^(const {name}: Address = )todo!\("[^"]*"\);$', lambda m: m[1] + value + ";", b, flags=re.M)
        need(n == (1 if start == blocks[0][0] else 0), f"{name} is not one todo! constant of the first sample")
    done.append((start, b))
need("todo!" not in "".join(b for _, b in done), "a todo! is left")
for name in ("TREASURY", "MINT"):
    address = VALUES[name].split('"')[1]
    row = "| Treasury |" if name == "TREASURY" else "| USDC mint |"
    lines = [x for x in text.split("\n") if x.startswith(row)]
    need(len(lines) == 1 and lines[0].split("|")[3].strip() == f"`{address}`", f"section 2 does not give {address}")
example = re.findall(r"The terms of the example in section 1:\n\n```text\n([0-9a-f ]+)\n```\n", text)
need(len(example) == 1, "the bytes of the example are missing")

out.mkdir(parents=True, exist_ok=True)
(out / "guide.rs").write_text("".join(f"// ---- sample {i}, line {s} of the guide\n{b}\n" for i, (s, b) in enumerate(done, 1)))
for i, (_, b) in enumerate(done, 1):
    (out / f"block-{i:02}.rs").write_text(b)
(out / "example_terms.txt").write_text(example[0])
print(f"{len(done)} samples, {len(VALUES)} constants filled in, from {guide}")
