"""Run from the edition directory, e.g. python3 calculate.py 14 1628 2000."""
from pathlib import Path
import sys
if not __debug__:raise SystemExit("Interval checks need Python assertions enabled")
starts=list(map(int,sys.argv[1:])) or [14,20,114,1628,2000]
if not all(1<=i<=100000 for i in starts):raise SystemExit("Use starts 1 through 100000")
src0=Path('bounds.py').read_text().split('out=csv.writer')[0]
exec(src0.replace("N=2000",f"N={max(starts)}"))
class Trace:
    def writerow(self,row):pass
trace=Trace()
prefix=[const(0)]
for i in range(1,max(starts)):
    prefix.append(add(prefix[-1],logs(i)) if prime[i] else prefix[-1])
for a in starts:
    theta=prefix[a-1]
    co=coeff(add(theta,const(S//2)))
    pieces=points=0;spans=[]
    try:
        state=first()
        if state==1:
            cut=600000
            while cut<=6000000000:
                if 2*theta[1]<(cut-1)*S and budget(cut)[0]>ceil(T,(cut-2)**3)+ceil(2*T,(cut-1)**2):break
                cut*=10
            else:raise ArithmeticError('No finite cutoff certified')
            assert a>=2 and n+1<cut and n+1>=3
            partition(n+1,cut-1)
        print(a,[(l-a+1,h-a+1) for l,h in spans],points,'singleton tests',pieces,'total pieces')
    except (ArithmeticError,AssertionError) as err:
        print(a,'INCONCLUSIVE',str(err))
