from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
version = subprocess.check_output(['lean','--version'], cwd=root, text=True)
assert 'version 4.16.0,' in version and 'commit 128a1e6b0a82' in version
print(version.strip())
source = (root/'Main.lean').read_text(encoding='utf-8')
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', source)
log = subprocess.check_output(['lean','-DwarningAsError=true','Main.lean'],cwd=root,text=True)
print(log,end='')
reports = re.findall(r"'[^']+[.]([^.']+)' depends on axioms: *\[([^\]]*)\]",log)
assert {n for n,_ in reports} == {'shape','large15','upper21','sharp21','witness'}
for _, axioms in reports:
    assert set(axioms.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
print('PASS: five declarations, placeholder and axiom audits.')
