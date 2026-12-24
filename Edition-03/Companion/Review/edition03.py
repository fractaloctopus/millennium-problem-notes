"""Worked examples in Notes 01 and 06. Standard Python 3.11+.
The floating point checks here do not give interval proofs or reproduce the full scans.
"""
from math import sqrt,fsum,log,isqrt
from array import array
assert __debug__
N=3*2821771+10
sieve=bytearray([1])*(N+1)
sieve[:2]=bytes(2)
for n in range(2,isqrt(N)+1):
    if sieve[n]:sieve[n*n::n]=bytes((N-n*n)//n+1)
def W(i):return log(i) if sieve[i] else 0.
def offset(i):
    return i*W(2*i+1)/(2*i+1)-.5-1/(8*i*(i+1)*(2*i+1))
def peak(p):
    x=(5*p+3)//4
    y=(3*p+1)//2
    d=y-1-x
    # Recover U(p) directly from its two prime ranges.
    U=fsum((1 if i>p else -1)*W(i) for i in range(2,2*p+1) if sieve[i])
    r=U+offset(p)
    ell=U-W(2*p-1)+2*W(p)+offset(p-1)
    assert ell>=0>=r
    def delta(i):return W(2*i-1)-2*W(i)
    def partial(seq):
        v=0.;correction=0.
        for term in seq:
            t=term-correction
            nxt=v+t
            correction=(nxt-v)-t
            v=nxt
            yield v
    def weight(i):return sqrt(p)/(6*i*(i+1))
    score=fsum((3 if i<x else 1)*weight(i)*v for i,v in enumerate(partial(delta(j) for j in range(p+1,y)),p+1))
    pos=array('d',partial(max(0.,delta(i)) for i in range(x+1,y)))
    neg=array('d',partial(max(0.,-delta(i)) for i in range(x+1,y)))
    P,M=pos[-1],neg[-1]
    alpha=min(P,M)/P if P else 0
    beta=min(P,M)/M if M else 0
    # Endpoint deviations vanish, so only interior terms are needed.
    interior=range(x+1,y-1)
    A=fsum(weight(i)*(pos[i-x-1]-(i-x)*P/d) for i in interior)
    D=fsum(weight(i)*(neg[i-x-1]-(i-x)*M/d) for i in interior)
    B=score-alpha*A+beta*D
    Z=B+A-D
    ds=1/x-1/y
    lam=(log((y+1)/(x+1))-x*ds)/(d*ds)
    radius=abs(P-M)*sqrt(p)*ds*(1-lam)/6
    T=min(radius,abs(P-M)*max(fsum(weight(i)*(i-x)/d for i in interior),
                              fsum(weight(i)*(y-1-i)/d for i in interior)))
    K=sqrt(p)*((1/(p+1)-1/x)/2+ds/6)
    assert abs(score-Z)<=T+1e-12
    if p==17:
        def V(n):
            return fsum((fsum(W(i) for i in range(1,j+1))-j)/(j*(j+1)) for j in range(n,2*n))+1/(16*n*n)
        margin=sqrt(p)*((2*V(x)+V(y))/3-V(p))
        assert abs(margin-.00006201)<5.1e-9 and score<0<margin
        print('Original prime-only margin',format(margin,'.10f'))
    print(p,'score, Z, original floor, signs only, measured',*[format(e,'.10f') for e in (score,Z,Z-radius,Z+K*r-T,Z-T)])
    return score,Z+K*r-T,Z-T
for p,values in [(17,(-.00529897,)),(19,(.08821064,.00858789,.07966441)),
                 (2821733,(.04819459,.02322145,.02333780)),(2821771,(.05016314,.02260191,.02467790))]:
    actual=peak(p)
    assert all(abs(a-b)<5.1e-9 for a,b in zip(actual,values))
for A,expected in [(-6,[8,8,12,18,10]),(-1,[8,8,12,8,16]),(4,[8,8,12,8,16])]:
    counts=[1+sum((y*y-x**3-A*x)%p==0 for x in range(p) for y in range(p)) for p in (5,7,11,13,17)]
    assert counts==expected
    print('A',A,'point counts',*counts)

