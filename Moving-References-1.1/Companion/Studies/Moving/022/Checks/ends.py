"""Cross-check the upper endpoints using finite sums of squared changes.
No use of a partial-fraction expansion or estimates of an infinite tail.
Pass the path to 022 as the only argument. Requires the independent
prefix check and the stopping implications for the restarted sign.
"""
from decimal import Decimal as D,getcontext
import csv,sys,math
from pathlib import Path
assert __debug__
getcontext().prec=66
M=10**50
T=Path(sys.argv[1])
def logbounds(n):
    # The input here is at most 1,592,309. The error in the correctly
    # rounded decimal logarithm, after scaling, is below one unit.
    l=int(D(n).ln()*M)
    return (l-1,l+2)
def trials(n):
    return n>1 and all(n%i for i in range(2,math.isqrt(n)+1) if i<n)
def csvdata(file):
    with file.open() as f:return [list(map(int,s)) for s in list(csv.reader(f))[1:]]
rows=csvdata(T/'study.csv')
P=csvdata(T/'numerical/prefix.csv')
assert len(rows)==len(P)==10000
wanted=set()
for a,lo,hi,*rest in rows:
    if hi:wanted.update((a-1,a+hi-2,a+hi-1))
# For i>=2 the squared change equals (i-1-2t)^2 / [4(i-1)^2 i^2(i+1)^2].
# At each i sum the three coefficients of 1, -t, t^2 separately, rounding
# down at scale M. For a span of j steps each sum has error at most j units.
records={}
A=B=C=0
maxidx=max(wanted)
for i in range(2,maxidx+1):
    v=i*i*(i+1)*(i+1)
    A+=M//(4*v)
    B+=M//((i-1)*v)
    C+=M//((i-1)**2*v)
    if i in wanted:records[i]=A,B,C
def box_square(x,y,den):
    assert x<=y and den>0
    return ((0 if x<=0<=y else min(x*x,y*y))//den**2,-(-max(x*x,y*y)//den**2))
def signs(a,n,l,h):
    j=n-a
    A,B,C=[x-y for x,y in zip(records[n-1],records[a-1])]
    # Multiplying by M^3 leaves the exact integer endpoints below.
    loss_lo=A*M*M-(B+j)*h*M+C*l*l
    loss_hi=(A+j)*M*M-B*l*M+(C+j)*h*h
    il,iu=box_square(l-(a-1)*M,h-(a-1)*M,2*(a-1)*a)
    ll,lh=logbounds(n)
    zl,zu=box_square(l+ll-n*M,h+lh-n*M,2*n*(n+1))
    dl,du=box_square((n-1)*(M+ll)-2*h,(n-1)*(M+lh)-2*l,2*(n-1)*n*(n+1))
    s_lo=(il-zu-du)*M-loss_hi
    s_hi=(iu-zl-dl)*M-loss_lo
    assert s_lo<=s_hi
    return s_lo,s_hi,n>=8 and n*M>=2*(h+lh)
l=h=confirmed=short=0
closest=10**160
for a,(r,p) in enumerate(zip(rows,P),1):
    k=a-1
    if trials(k):
        x,y=logbounds(k)
        l+=x;h+=y
    assert r[0]==p[0]==a
    lo,hi=r[1:3]
    assert lo==p[1] and min(hi,p[3])==p[2]
    if not hi:
        assert not lo and not p[4]
        continue
    assert a>6 and not p[5] and lo>0
    n=a+hi-1
    assert n+1==r[5]
    if hi<p[3]:
        assert not p[4] and a==15
        short+=1
    else:assert p[4] # settled at the cut, hence reset positive thereafter
    _,s_hi,_=signs(a,n,l,h)
    s_lo,_,late=signs(a,n+1,l,h)
    assert s_hi<0<s_lo and late,(a,n)
    closest=min(closest,-s_hi,s_lo)
    confirmed+=1
assert confirmed==9984 and short==1
print('Finite squared-change sums through index',maxidx)
print(confirmed,'nonempty rows. All last retained signs negative, all next retained signs positive and in the late region.')
print('The restart sign follows from the earlier checked cut except for start 15, covered directly.')
print('Lower bound on the smallest absolute retained score among the tested pairs (units of 10^-150):',closest)

