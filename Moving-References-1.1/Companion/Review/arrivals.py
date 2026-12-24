"""Check the three paired denominator changes, two counterfactual ranges and their exact one-step identities.
All calculations use Python 3.11+ decimal arithmetic. No external input or imports of study code.
"""
from decimal import Decimal as D,getcontext
from math import isqrt
assert __debug__
getcontext().prec=48
def prime(n):return n>1 and all(n%i for i in range(2,isqrt(n)+1))
def change(last,new):return 2*new*(last-new)
for a,b,ref in [(2563,2579,(-3146,90395,-27922,65187)),(4310,4327,(-25662,39180,-41263,23386)),(7133,7151,(-6273,38582,-16322,28447))]:
    assert next(i for i in range(a,b+1) if prime(i))==b
    line=[]
    for raw,weight in [(False,False),(True,False),(False,True),(True,True)]:
        u=B=D(0)
        for j,n in enumerate(range(a,b+1),1):
            x=D(n).ln() if n==b else D(0)
            z=((j-1)*u+(x-1)/(2*(n if raw else a)))/(j+1)
            B+=change(u,z)*(j+1)/((n+1) if weight else a)
            u=z
        line.append(16*a**3*B)
    print(a,b,*[f'{v:+.8f}' for v in line])
    assert [round(t*1000000) for t in line]==list(ref)
def next_sums(retained,step,q,c,w,x):
    v=(x-c)/(2*q)
    nextvalue=retained+w*change(step,v)
    rhs=(2*retained+w*step**2)*q*q-w*(x-c-q*step)**2
    assert abs(rhs/(2*q*q)-nextvalue)<D('1e-39')
    return nextvalue,v
for a,ref in [(14,(11,36)),(14088,(21,64))]:
    theta=sum((D(i).ln() for i in range(2,a) if prime(i)),D(0))
    S=B=u=D(0)
    d=(theta-a+1)/(2*(a-1)*a)
    eligible=[]
    for r in range(64):
        n=a+r
        def pair(x):
            old,D1=next_sums(S,d,n*(n+1),n-theta,D(1),x)
            new,U1=next_sums(B,u,n*(r+2),1-2*n*r*u,D(r+2)/(n+1),x)
            return old,new,D1,U1
        t,b,_,_=pair(D(n).ln())
        if t<0<b:eligible.append(r+1)
        S,B,d,u=pair(D(0))
    assert eligible==list(range(ref[0],ref[1]+1))
    print('Eligible at start',a,'from',eligible[0],'through',eligible[-1])

