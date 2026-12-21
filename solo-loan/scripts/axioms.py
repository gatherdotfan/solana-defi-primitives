"""Generate and validate one dependency report per named theorem in the model."""
import os
from pathlib import Path
import re
import subprocess
def validate_source(src):
    if re.search(r'\b(sorry|axiom|admit|unsafe|partial|opaque)\b', src):
        raise ValueError('untrusted declaration')
    names = re.findall(r'^theorem (\w+)', src, re.M)
    if len(names) != len(set(names)) or len(names) != len(re.findall(r'\btheorem\b', src)):
        raise ValueError('unaccounted theorem')
    manifest = Path(__file__).with_name('required-theorems.txt').read_text().splitlines()
    required = [line.strip() for line in manifest if line.strip() and not line.startswith('#')]
    if len(required) != 31 or len(set(required)) != 31:
        raise ValueError('invalid required theorem manifest')
    missing = set(required) - set(names)
    if missing:
        raise ValueError('missing proofs: ' + ', '.join(sorted(missing)))
    return names


def main():
    src = Path('SoloLoan.lean').read_text()
    validate_source(src)
    reference = Path('Reference.lean').read_text()
    names = validate_source(src + '\n' + reference)
    expected = {'evaluate_iff','accept_iff','reject_iff','attempt_correct'}
    if not expected <= set(names):
        raise SystemExit('missing reference proofs')
    path=Path('../artifacts/Audit.lean')
    path.write_text(reference + '\n' + ''.join(f'#print axioms SoloLoan.{n}\n' for n in names))
    out=subprocess.check_output([os.environ['LAKE'],'env','lean',str(path)],text=True)
    print(out)
    Path('../artifacts/axioms.txt').write_text(out)
    for name in names:
        hits=re.findall(r"^'SoloLoan\."+name+r"' (does not depend on any axioms|depends on axioms: \[[^\]]*\])$",out,re.M)
        if len(hits)!=1:
            raise SystemExit('missing axiom report for '+name)
        if '[' in hits[0] and set(re.findall(r'[\w.]+',hits[0].split('[')[1]))-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('unexpected axiom in '+name)
    print('Audited',len(names),'theorems')

if __name__ == '__main__':
    main()
