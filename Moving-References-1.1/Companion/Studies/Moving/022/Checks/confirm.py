"""Cross-check the two formal verification reports. Does not invoke Lean."""
from pathlib import Path
from hashlib import sha256
import json
if not __debug__:raise RuntimeError('Run with assertions enabled')
here=Path(__file__).resolve().parent
study=here.parent
reports=json.loads((here/'formal.json').read_text())
original=json.loads((study/'declarations.json').read_text())
ins=(here/'Inspect.txt').read_text()
def digest(p):return sha256(p.read_bytes()).hexdigest()
assert reports['verifiedCommands'][-1][2]==digest(here/'Inspect.txt')
assert len(reports['verifiedCommands'])==51
names=set()
assert len(original)==12
for a,b in zip(original,reports['freshResults'],strict=True):
    assert a['module']==b['module']
    assert digest(study.parent/'Lean'/(b['module']+'.lean'))==a['sha256']==b['source_sha256']
    assert len(a['targets'])==b['matched']==a['matched']
    assert b['replayed']==len(b['declarations'])==a['replayed']
    old={x['name']:x for x in a['declarations']}
    assert set(old)=={x['name'] for x in b['declarations']}
    for t in a['targets']:
        assert t in old and ("'"+t+"' depends on axioms:") in ins
        names.add(t)
    for new in b['declarations']:
        o=old[new['name']]
        assert new['ok'] and o['statement']==new['statement']
        assert set(new['axioms'])==set(o['axioms'])<= {'propext','Classical.choice','Quot.sound'}
assert len(names)==38 and sum(b['replayed'] for b in original)==91
print('12 modules. 38 named targets. 91 replayed declarations in the compared reports.')
print('This script checks the reports. Rebuilding the proof requires Lean.')
