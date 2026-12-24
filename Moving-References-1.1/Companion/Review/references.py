"""Direct numerical checks for What changes when I move the reference? Python 3.11+.
All H and R below use their definitions. No imports of the study's calculations.
This recomputes examples. Decimal arithmetic here is not an interval certificate.
"""
from decimal import Decimal as Q, getcontext
from math import isqrt
from functools import lru_cache
getcontext().prec=54
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
@lru_cache(maxsize=None)
def logweight(n):
    return Q(n).ln() if prime(n) else Q(0)
delayed=[(14088,14107,14153),(33226,33247,33289),(33227,33247,33289),(35604,35617,35759),(35605,35617,35759),(35606,35617,35803),(38480,38501,38561),(38481,38501,38561),(38482,38501,38561),(58809,58831,58897),(58810,58831,58897),(58811,58831,58897),(58812,58831,58897),(58813,58831,58901),(58814,58831,58901),(58815,58831,58901),(69517,69539,69767)]
R=[Q(0)]
prefix=[Q(0),Q(0)]
for n in range(1,1+max(q[2] for q in delayed)+1):
    R.append(R[-1]+(logweight(n)-1)/(2*n))
    prefix.append(prefix[-1]+R[-1])
def H(n,k):
    return (prefix[n]-prefix[k])/(n-k) if n>k else R[k]
def excess(a,b,c):
    return (a*a-2*b*b+c*c-(a-b)**2-(c-b)**2)/2
def contrast(i,k):
    l,m,r=R[i-1:i+2]
    prev,mean,nxt=[H(j,k) for j in (i-1,i,i+1)]
    return excess(l-prev,m-mean,r-nxt)-excess(l-mean,m-mean,r-mean)
def windows(a,b):
    S=B=A=Q(0)
    for n in range(a,b+1):
        S+=2*contrast(n,0)/(n+1)
        x=2*contrast(n,a-1)
        B+=x/(n+1)
        A+=x/(n-a+2)
        assert A<0
        yield n,S,B,A
if __name__=='__main__':
    for start,end in [(1,1),(2,2),(4,4),(4,5),(20,41),(114,127)]:
        n,S,B,A=list(windows(start,end))[-1]
        print(start,n,*[f'{v:+.12f}' for v in (S,B,A)])
    assert [n for n,S,B,A in windows(115,131) if S<0<B]==[127,128,129,131]
    for a,f,end in delayed:
        assert next(q for q in range(a,end+1) if prime(q))==f<end
        z=list(windows(a,end))
        assert [n for n,S,B,A in z if S<0<B]==[end]
        if a==14088:
            for n,S,B,A in z:
                if n in (f,end-1,end):
                    print(a,n,*[f'{v:+.11E}' for v in (S,B,A)])
    print('All 17 delayed starts reproduced through their first reversals.')

