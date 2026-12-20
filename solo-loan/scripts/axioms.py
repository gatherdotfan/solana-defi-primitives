"""Generate and validate one dependency report per named theorem in the model."""
import os
from pathlib import Path
import re
import subprocess
src = Path('SoloLoan.lean').read_text()
if re.search(r'\b(sorry|axiom|admit|unsafe|partial|opaque)\b',src):
    raise SystemExit('untrusted declaration')
names = re.findall(r'^theorem (\w+)',src,re.M)
if len(names) != len(set(names)) or len(names) != len(re.findall(r'\btheorem\b',src)):
    raise SystemExit('unaccounted theorem')
if not {'trace_coverage','trace_terminal','trace_lender','trace_immutable','fallback_lock',
        'sweep_bound','rejected','funding','strict_default','rounding','conserved','rent_bounds',
        'trace_delivery_consumed','trace_refund_consumed','trace_no_reinit'} <= set(names):
    raise SystemExit('missing proof')
path=Path('../artifacts/Audit.lean')
path.write_text('import SoloLoan\n' + ''.join(f'#print axioms SoloLoan.{n}\n' for n in names))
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
