"""Python 3.11+. Run without flags that disable assertions. See README.md."""
import csv
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("Assertions must be enabled")
getcontext().prec = 65
T = D("0.0233")
def exact_constants():
    # Positive rational lower bounds for the three square roots.
    a, b, d = Q(707,1000), Q(894,1000), Q(816,1000)
    assert a*a < Q(1,2) and b*b < Q(4,5) and d*d < Q(2,3)
    upper = 2*(1-a)*(1-(2*b+d)/3)
    assert upper < Q(78,1000) < Q(233,10000)+Q(1,16)
    for i in range(-100,101):
        for j in range(-100,101):
            # i and j are B-t and F-t, with the same arbitrary unit.
            assert (i>=0 and 3*(i-j)<=2*i) == (-2*j<=j-i<=j)
            if i>=0 and 3*(i-j)<=2*i:
                assert 3*j>=i and j>=0
    print("Exact bound c <",upper,"< 0.078. Passed 40,401 algebra checks.")
def small():
    # Rebuild theta, psi and both scores directly without the segmented scanner.
    N=610
    W=[D(0) for _ in range(N)]
    A=W.copy()
    for r in range(2,N):
        if all(r%q for q in range(2,isqrt(r)+1)):
            W[r]=D(r).ln()
            k=r
            while k<N:
                A[k]=W[r]
                k*=r
    from itertools import accumulate
    theta,psi=list(accumulate(W)),list(accumulate(A))
    def V(f,n):
        return sum((f[j]-j)/(j*(j+1)) for j in range(n,2*n))+D(1)/(16*n*n)
    def U(i):return theta[2*i]-2*theta[i]
    def R(i):return i*W[2*i+1]/(2*i+1)-D(".5")-D(1)/(8*i*(i+1)*(2*i+1))
    def H(i):return U(i)+R(i)
    peaks=[]
    for p in range(3,201):
        x,y=(5*p+3)//4,(3*p+1)//2
        def M(f):return (2*V(f,x)+V(f,y))/3-V(f,p)
        assert abs(2*p*(p+1)*(V(theta,p+1)-V(theta,p))-H(p))<D("1e-54")
        picked=V(theta,p)>=max(V(theta,p-1),V(theta,p+1))
        assert picked==(H(p-1)>=0>=H(p))
        if picked:peaks.append(p)
        def score(path):
            return D(p).sqrt()*sum(path(i)/(2*i*(i+1)*(1 if i<x else 3)) for i in range(p,y))
        F=score(lambda i:U(i)-U(p))
        residual=score(lambda i:U(p)+R(i))
        assert abs(D(p).sqrt()*M(theta)-F-residual)<D("1e-55")
        if p==17:
            jumps=[U(j)-U(j-1) for j in range(x+1,y)]
            a,b=sum(max(z,0) for z in jumps),sum(max(-z,0) for z in jumps)
            def removed(i):
                return min(a,b)*sum(max(z,0)/a-max(-z,0)/b for z in jumps[:max(0,i-x)])
            B=F-score(removed)
            L=D(p).sqrt()*M(psi)
            assert picked and L>-D(1)/16 and F<B<0
            print(f"p=17  L={L:.12f}  F={F:.12f}  B={B:.12f}")
    print("Direct slope, selection and residual checks for 3 through 200. Peaks:",*peaks)
def scan(file,old=None):
    peaks=[]
    data=[]
    for row in csv.DictReader(Path(file).open()):
        p=int(row['p'])
        assert 13<=p<=4_000_000_000 and (not peaks or p>peaks[-1])
        assert D(row['left'])>=0>=D(row['right'])
        peaks.append(p)
        F,B=D(row['F']),D(row['B'])
        loss=B-F
        slack=2*(B-T)/3-loss
        assert abs(loss-D(row['loss']))<D("1e-14")
        assert abs(slack-D(row['slack']))<D("1e-14")
        data.append((p,B,F,slack))
    assert len(peaks)==104192 and peaks[:3]==[13,17,19]
    assert [p for p,b,f,s in data if b<T or s<0]==[17]
    assert [p for p,b,f,s in data if f<T]==[17]
    print("104,192 rows. The only observed failure was at the peak p = 17. Last detected peak:",peaks[-1])
    for lo,hi,n in [(19,610000000,38937),(610000001,2000000000,40672),(2000000001,4000000000,24581)]:
        a=[z for z in data if lo<=z[0]<=hi]
        assert len(a)==n
        print(f"{lo} to {hi}: {n} peaks")
        for k,name in enumerate(["","B","F","slack"]):
            if k:
                v,p=min((r[k],r[0]) for r in a)
                print(f"  min {name} {v:.8f} at {p}")
        q,p=max(((b-f)/(b-T),p) for p,b,f,s in a if b>T)
        print(f"  max loss fraction {q:.6%} at {p}")
    a=[r for r in data if r[0]>17]
    signs=[sum((f>b)-(f<b)==j for p,b,f,s in a) for j in (1,-1,0)]
    assert signs==[53011,51178,1]
    assert [p for p,b,f,s in data if f==b]==[13,19]
    assert all((b>=T if f>=b else s>=0) for p,b,f,s in a)
    print("Above 17, positive, negative and zero contributions:",*signs)
    if old:
        rows=list(csv.DictReader(Path(old).open()))
        assert len(rows)==38001 and all(D(r['L_low'])>-D(1)/16 for r in rows)
        assert [int(r['p']) for r in rows[:2]]==[5,7]
        assert [int(r['p']) for r in rows[2:]]==[p for p in peaks if p<=600000000]
        print("All 37,999 overlapping peak positions match addendum 01A.")
        p=595870147
        assert int(min(rows,key=lambda r:D(r['L_low']))['p'])==p
        print(f"F at the minimum of L in 01A: {data[peaks.index(p)][2]:.10f}")
if __name__=="__main__":
    exact_constants()
    small()
    if len(sys.argv)>1:scan(*sys.argv[1:])

