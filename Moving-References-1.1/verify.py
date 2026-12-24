"""Independent spot calculation and evidence checks. Python >= 3.11.
Running sums of observed levels are used for both references. No study code
is imported. The decimal calculations here are diagnostics, not enclosures.
Run with -IB. --export writes plotting inputs in the review copy.
"""
from decimal import Decimal as D,getcontext
from math import isqrt
from pathlib import Path
from itertools import groupby
from functools import lru_cache
import csv,json,hashlib,sys,io,re
if not __debug__:raise SystemExit("Assertions are required")
getcontext().prec=64
here=Path(__file__).resolve().parent
base=here/'Companion/Studies/Moving'
root=base/'022'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def table(path):
    with path.open(newline='') as f:
        return [list(map(int,r)) for r in list(csv.reader(f))[1:]]
def figure(file,rows):
    f=io.StringIO()
    csv.writer(f,lineterminator='\n').writerows(rows)
    dest=root/file
    if sys.argv[1:]==['--export']:dest.write_bytes(f.getvalue().encode())
    assert f.getvalue().encode()==dest.read_bytes(),file
def intervals(v):
    return [(z[0],z[-1]) for _,g in groupby(enumerate(v),lambda p:p[1]-p[0]) for z in [[p[1] for p in g]]]
@lru_cache(None)
def log(n):return D(n).ln()
def reading(n):
    return log(n) if n>1 and all(n%p for p in range(2,isqrt(n)+1)) else D(0)
def start():return D(0),D(0),D(0),D(0),D(0)
def step(state,i,n,x):
    # State holds current R, sum R(0)..R(i-1), H(i-2), H(i-1), accumulated score.
    # i is the new index on the averaging clock, n the index on the original clock.
    R,total,Hleft,H,score=state
    R+= (x-1)/(2*n)
    total+=R
    Hright=total/(i+1)
    score-=2*(R-H)*(Hright-2*H+Hleft)/(n+1)
    return R,total,H,Hright,score
def trace(a,stop,actual):
    retained,restarted=start(),start()
    for n in range(1,a):retained=step(retained,n,n,reading(n))
    retained=retained[:4]+(D(0),)
    for m in range(1,stop+1):
        n=a+m-1
        x=reading(n) if actual else log(n)
        A=step(retained,n,n,x)
        B=step(restarted,m,n,x)
        yield m,n,A[4],B[4],int(A[4]<0<B[4])
        if actual:retained,restarted=A,B
        else:
            retained=step(retained,n,n,D(0))
            restarted=step(restarted,m,n,D(0))
def run():
    P=table(root/'numerical/prefix.csv')
    Q=table(root/'study.csv')
    assert len(P)==len(Q)==10000
    assert all(x[0]==y[0]==a and x[1]==y[1] and x[2]==min(y[2],x[3]) and
       x[4]==int(x[2]==x[3]) and x[5]==int(a<=6) for a,(x,y) in enumerate(zip(P,Q),1))
    assert all((lo==hi==firstout==0 or (1<=lo<=hi and firstout==a+hi)) for a,lo,hi,_,_,firstout,_,_ in Q)
    assert all(x[:3]==y[:3] for x,y in zip(Q,table(here/'Companion/Review/data/exits021.csv')[:2000],strict=False))
    assert sum(x[3] for x in P)==48513242 and sum(x[4] for x in P)==9983
    empty=[x[0] for x in Q if not x[2]]
    assert empty==list(range(1,14))+[16,17,29]
    print('10,000 starts. Checked overlap of the two reports at every start.')
    print('48,513,242 proposals in the prefix table. 9,984 nonempty. Empty starts',empty)
    print('9,983 pass at the cut. Six negative caps. The first 2,000 intervals match revision 021.')
    ratios=[(x[0],x[3],y[2]) for x,y in zip(P,Q) if y[2]]
    top=max(ratios,key=lambda x:D(x[2])/x[1])
    assert top==(9950,9826,1582359)
    print('Maximum last length / prefix cut at',top)
    actual=list(trace(115,17,True))
    assert intervals([n for m,n,s,b,t in actual if t])==[(127,129),(131,131)]
    print('Observed start 115 through 131. Passing endpoints 127 to 129 and 131.')
    for a in [1,2,3,4,5,6,14,15,16,17,29,114,115]:
        lo,hi=Q[a-1][1:3]
        shots=list(trace(a,max(P[a-1][3],hi+1),False))
        assert intervals([m for m,n,s,b,t in shots if t])==([(lo,hi)] if lo else [])
        if a==115:
            assert (lo,hi)==(11,1930)
            rows=[['length','endpoint','observed_S','observed_B','observed_pass','proposed_S','proposed_B','proposed_pass']]
            for obs,hyp in zip(actual,shots):
                assert obs[:2]==hyp[:2]
                rows.append([*obs,*hyp[2:]])
            figure('at115.csv',rows)
            print('Proposals at 115. Lengths 11 to 1930 pass. Tested through 1931.')
    print('Rebuilt scores at 13 starts from the running means.')
    modules={}
    with (base/'Lean/modules.csv').open() as f:
        for name,revision,sha in list(csv.reader(f))[1:]:
            assert digest(base/'Lean'/name)==sha
            modules[name]=revision
    assert len(modules)==62
    for name in modules:
        for dep in re.findall(r'(?m)^import (\S+)',(base/'Lean'/name).read_text()):
            assert dep.startswith(('Lean','Mathlib','NavierStokes')) or dep+'.lean' in modules,dep
    logs=json.loads((root/'declarations.json').read_text())
    matched=replayed=0
    summary=[]
    for r in logs:
        file=r['module']+'.lean'
        assert modules[file]=='022' and digest(base/'Lean'/file)==r['sha256']
        assert len(r['declarations'])==r['replayed'] and len(r['targets'])==r['matched']
        assert all(set(v['axioms'])<={'propext','Classical.choice','Quot.sound'} for v in r['declarations'])
        prefix='2' if r['module'] in ['Barrier','Units','Delay'] else '1'
        summary.append(f"{r['module']}{prefix} {r['matched']} matched {r['replayed']} replayed")
        for key in r['targets']:
            v,=[x for x in r['declarations'] if x['name']==key]
            summary.append(f"{key} {v['axioms']} {v['statement']}")
        matched+=r['matched']
        replayed+=r['replayed']
    assert '\n'.join(summary)+'\n'==(root/'verification.txt').read_text()
    assert (len(logs),matched,replayed)==(12,38,91)
    print('62 source hashes. Saved records for 022 agree on 12 modules, 38 target matches and 91 replayed declarations.')
    print('These are comparisons against saved records. No Lean kernel or full prefix scan runs in this script.')
if __name__=='__main__':run()

