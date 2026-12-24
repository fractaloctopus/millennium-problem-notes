"""Use python3 study.py 14 15 1628 99937 or python3 study.py --study."""
import sys
from pathlib import Path
if not __debug__:raise SystemExit('Run with assertions enabled')
study=sys.argv[1:]==['--study']
starts=(list(range(1,10001))) if study else list(map(int,sys.argv[1:])) or [14,15,114,1628,14088,99937]
if not all(1<=x<=100000 for x in starts):raise SystemExit('Starts must be between 1 and 100000')
old=Path('../020')
exec((old/'bounds.py').read_text().replace('K=4096','K=131072').split('out=csv.writer')[0].replace('N=2000',f'N={max(starts)}'))
class Trace:
    def writerow(self,row):pass
trace=Trace()
pref=[const(0)]
for i in range(1,max(starts)):
    pref.append(add(pref[-1],logs(i)) if prime[i] else pref[-1])
def late(n):return n>=8 and n*S>=2*(theta[1]+logs(n)[1])
def check(i):
    global probes
    probes+=1
    test=retained(i,i)
    if not test:raise ArithmeticError('unresolved retained score')
    return test>0
def solve():
    global pieces,points,spans,theta,co,probes
    theta=pref[a-1];co=coeff(add(theta,const(S//2)))
    pieces=points=probes=0;spans=[]
    state=first()
    stable=cut=0
    if state>0:
        stable=n+1
        assert a>=2 and stable>=8 and b[0]>0 and (stable-a)*S>=2*logs(stable)[1]
        assert d[1]*4*stable<=-S
        # Use the first point where both late and settled have been certified.
        cut=max(stable,ceil(2*theta[1],S))
        while not late(cut):
            cut=max(cut+1,ceil(2*(theta[1]+logs(cut)[1]),S))
        if stable<cut:partition(stable,cut-1)
        if check(cut):
            lo,hi=cut,2*cut
            while check(hi):
                lo,hi=hi,2*hi
                if hi>10**11:raise ArithmeticError('no upper bracket yet')
            while hi-lo>1:
                mid=(lo+hi)//2
                if check(mid):lo=mid
                else:hi=mid
            merge(cut,lo,True,'monotone suffix')
    if len(spans)>1:raise ArithmeticError(('separate intervals',spans))
    if not spans:return [a,0,0,stable,cut,0,0,probes]
    l,u=spans[0]
    assert late(u+1) and not check(u+1) and check(u)
    return [a,l-a+1,u-a+1,stable,cut,u+1,int(stable<=u+1),probes]
out=csv.writer(sys.stdout)
out.writerow('start,first_length,last_length,reset_stable_n,combined_cut_n,first_excluded_n,settled_certificate_at_exit,retained_probes'.split(','))
for a in starts:
    try:out.writerow(solve())
    except (ArithmeticError,AssertionError) as err:
        if study:raise
        print(a,'INCONCLUSIVE',str(err))
