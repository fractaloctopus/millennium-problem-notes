from pathlib import Path
from functools import lru_cache
import csv
src=Path('../016/windows.py').read_text()
exec(src.split('# Independent signed')[0].replace('N=100000','N=2000'))
logs=lru_cache(None)(logs)
K=4096
Q=10**46
def ceil(x,y):return -(-x//y)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[1],x[1]-y[0]
def mul(x,y):
    p=x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]
    return min(p),max(p)
def square(x):
    l,u=x
    return (0 if l<=0<=u else min(l*l,u*u)),max(l*l,u*u)
def div(x,k):return x[0]//k,ceil(x[1],k)
def const(v):return v,v
def approx(n):
    f=div(const(Q*(6*n*n+3*n+1)),6*n**3)
    f=sub(f,div(const(Q),30*n**5))
    return f[0],f[1]+ceil(Q,42*n**7)
tails={K:approx(K)}
for i in range(K-1,0,-1):tails[i]=add(tails[i+1],div(const(Q),i*i))
def tail(n):return tails[n] if n<=K else approx(n)
def inv(n):return div(const(Q),n)
def coeff(t):
    p=sub(const(S),mul(const(2),t));q=add(const(S),mul(const(2),t))
    A=square(p);C=square(q)
    return A,mul(const(16),square(t)),C,sub(mul(const(2*S),p),mul(const(3),A)),sub(mul(const(3),C),mul(const(2*S),q))
def budget(n): # after zero prefix through n-1
    if n==a:return square(steps[a-1])
    v=const(0)
    for j in range(3):v=add(v,mul(co[j],sub(tail(a+j-1),tail(n+j-1))))
    v=add(v,mul(co[3],sub(inv(a-1),inv(n-1))))
    v=add(v,mul(co[4],sub(inv(n),inv(a))))
    return sub(square(steps[a-1]),div(v,16*Q))
def retained(l,u):
    # 0 means unknown, 1 means pass, -1 means fail
    f,b=budget(u)[0],budget(l)[1]
    # bound log by bitlength times log 2 unless a single endpoint
    x=logs(l) if l==u else ((l.bit_length()-1)*L2,u.bit_length()*U2)
    R=sub(sub(const(l*S),theta),x)
    z=(R[0]//(2*u*(u+1)),ceil(R[1]+(u-l)*S,2*l*(l+1)))
    d=((l*S-S-theta[1])//(2*(u-1)*u),ceil(u*S-S-theta[0],2*(l-1)*l))
    assert d[0]>=0 and z[0]>=0
    cost=add(square(z),square(sub(z,d)))
    if b<cost[0]:return 1
    if f>cost[1]:return -1
    return 0
def merge(l,u,ok,why):
    global pieces,points
    pieces+=1;points+=int(l==u)
    if ok:
        if spans and spans[-1][1]+1==l:spans[-1][1]=u
        else:spans.append([l,u])
    if a in [14,20,114,1628]:trace.writerow([a,l-a+1,u-a+1,int(ok),why])
def partition(l,u):
    st=retained(l,u)
    if st:merge(l,u,st>0,'envelope');return
    assert l<u,(a,l)
    mid=(l+u)//2
    partition(l,mid);partition(mid+1,u)
def single(x):
    global b,d
    z=div(add(mul(const(j-1),d),div(sub(x,const(S)),2*n)),j+1)
    return z,add(b,div(mul(const(2*(j+1)),mul(z,sub(d,z))),n+1))
def first():
    global b,d,n,j
    b=d=const(0)
    for j in range(1,3000):
        n=a+j-1
        z,score=single(logs(n))
        assert score[0]>0 or score[1]<0
        ok=score[0]>0
        if ok:
            st=retained(n,n)
            assert st
            ok=st>0
        merge(n,n,ok,'initial')
        d,b=single(const(0))
        if b[1]+square(d)[1]<0:return -1
        # j composites then next candidate at n+1. j >= 2 log(n+1)
        if b[0]>0 and j*S>=2*logs(n+1)[1]:return 1
    raise ValueError(a)
theta=const(0)
out=csv.writer(open('intervals.csv','w'));out.writerow('start low high intervals initial singles blocks'.split())
trace=csv.writer(open('blocks.csv','w'));trace.writerow('start low high pass reason'.split())
for a in range(1,2001):
    pieces=points=0;spans=[]
    co=coeff(add(theta,const(S//2)))
    st=first()
    if st==1:
        cut=600000
        assert cut>=2*theta[1]//S+2 and budget(cut)[0]>ceil(T,(cut-2)**3)+ceil(2*T,(cut-1)**2)
        partition(n+1,cut-1)
    assert len(spans)<=1,(a,spans)
    out.writerow([a,*([spans[0][0]-a+1,spans[0][1]-a+1] if spans else [0,0]),len(spans),j,points,pieces])
    if prime[a]:theta=add(theta,logs(a))
