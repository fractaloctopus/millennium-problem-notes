"""REC-020 | run python3 -I -B verify.py in any empty directory, Python >=3.10.
No rank table, data inputs, floating point calculations or project services.
This generates the certificate tables and checks the adaptive policies.
"""
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
from itertools import product
from pathlib import Path
import csv
K=768
D=2**24
S=10**14
W=10**24
def require(x,fail='certificate check'):
    if not x: raise ValueError(fail)
def table(name,header,rows):
    with open(name+'.csv','w',encoding='utf-8',newline='') as f:
        w=csv.writer(f); w.writerow(header.split()); w.writerows(rows)
def disc(a,b):return -16*(4*a**3+27*b*b)
@lru_cache(None)
def counts(a,b,p):
    # Explicit residue multiplicities, including at bad primes 2 and 3.
    v=[0]*p
    for y in range(p):v[y*y%p]+=1
    ans=1+sum(v[(x**3+a*x+b)%p] for x in range(p))
    if p<=17:
        require(ans==1+sum((y*y-x**3-a*x-b)%p==0 for x,y in product(range(p),repeat=2)))
    return ans
primes=[p for p in range(2,K+1) if all(p%i for i in range(2,isqrt(p)+1))]
def series(a,b):
    d=abs(disc(a,b)); require(d>0 and all(d%p**12!=0 for p in primes))
    require(d<=(K+1)**12) # larger primes cannot enter the minimality test
    coef=[0,1]+[0]*(K-1)
    for n in range(2,K+1):
        p=next(t for t in primes if n%t==0)
        ap=p+1-counts(a,b,p)
        if d%p==0:require(abs(ap)<=1)
        else:require(ap*ap<=4*p)
        coef[n]=ap*coef[n//p]
        if d%p and n%(p*p)==0:coef[n]-=p*coef[n//(p*p)]
        require(abs(coef[n])<=2*n)
    return coef[1:]
def space(h,good):
    cells=defaultdict(list)
    for a,b in product(range(-h,h+1),repeat=2):
        d=disc(a,b)
        if d and (not good or all(d%p for p in [5,7,11])):
            cells[tuple(counts(a,b,p) for p in [5,7,11])].append((a,b))
    return cells

def ceil(a,b):return -((-a)//b)
def atan(x,n):
    return sum((Q((-1)**k,(2*k+1)*x**(2*k+1)) for k in range(n)),Q(0))
# Machin identity and alternating arctangent series. Even truncations are lower.
require(Q(314159,100000)<16*atan(5,10)-4*atan(239,5))
require(16*atan(5,11)-4*atan(239,4)<Q(314160,100000))
@lru_cache(None)
def exp_bounds(n):
    h=10**10;t=isqrt(n*h*h)
    x=Q(628318*h,100000*(t+1)); y=Q(628320*h,100000*t)
    m=2**24
    # (1-y/m)^m < exp(-2 pi / sqrt(n)) < (1+x/m)^(-m)
    l=W-(ceil(y.numerator*W,m*y.denominator))
    r=ceil(W*m*x.denominator,m*x.denominator+x.numerator)
    for _ in range(24):l,r=l*l//W,ceil(r*r,W)
    lo=l*D//W;hi=ceil(r*D,W)
    require(0<lo<hi<D)
    return lo,hi
def interval(cs,l,r,divide):
    # Lower and upper include every rounding loss. S is the scale for values.
    lo=hi=0
    for n in range(K,0,-1):
        c=cs[n-1]*S
        d=n if divide else 1
        lo=c//d+lo*(l if lo>=0 else r)//D
        hi=ceil(c,d)+ceil(hi*(r if hi>=0 else l),D)
    return lo,hi
def direct(cs,l,r,divide):
    # Independent enclosure by signed termwise powers.
    tl=tr=S;lo=hi=0
    for n,c in enumerate(cs,1):
        j=n if divide else 1
        lo+=c*(tl if c>=0 else tr)//j
        hi+=ceil(c*(tr if c>=0 else tl),j)
        tl=tl*l//D; tr=ceil(tr*r,D)
    return lo,hi
def certify(a,b):
    d=abs(disc(a,b))
    cs=series(a,b)
    tests=[]
    for n in range(1,d+1):
        if d%n:continue
        l,r=exp_bounds(n)
        f,g=[interval(cs,l,r,z) for z in (False,True)]
        f2,g2=[direct(cs,l,r,z) for z in (False,True)]
        # Even the wider bounds must suffice.
        flo,fhi=min(f[0],f2[0]),max(f[1],f2[1])
        glo=min(g[0],g2[0])
        require(max(flo,-fhi)>S//1000 and glo>S//1000,(a,b,n,f,g,f2,g2))
        tests.append((a,b,n,l,r,flo,fhi,glo))
    return tests,cs
def point(a,b):
    # A bounded search only supplies witnesses. Failure never certifies rank zero.
    for den in range(1,12):
        for j in range(-4*den*den,700):
            t=j**3+a*j*den**4+b*den**6
            if t<=0 or isqrt(t)**2!=t:continue
            x0=x=Q(j,den*den);y0=y=Q(isqrt(t),den**3)
            for k in (1,2,4,8,16):
                require(y*y==x**3+a*x+b)
                if x.denominator>1:return [a,b,x0,y0,k,x]
                if not y:break
                slope=(3*x*x+a)/(2*y);z=slope*slope-2*x
                x,y=z,slope*(x-z)-y
    return None
universe=set(v for cells in (space(6,True),space(5,False)) for cell in cells.values() for v in cell)
require(len(universe)==154)
rank={};parts=[];info=[];coeffs=[];prows=[];maps=[(-4,0),(4,0)]
for a,b in sorted(universe-set(maps)):
    p=point(a,b)
    if p:
        prows.append(p);rank[a,b]='positive'
    else:
        t,cs=certify(a,b);parts+=t;coeffs.append([a,b]+cs)
        rank[a,b]='zero'
        info.append([a,b,abs(disc(a,b)),len(t),min(max(i[5],-i[6]) for i in t),min(i[7] for i in t)])
for a,b in maps:
    require(rank[-a//4,0]=='zero')
    for x in range(1,9): # polynomial degree at most 7 after cancellation
        require((x**3+a*x)*(x*x-a)**2 == x*(x*x+a)**3-4*a*x**3*(x*x+a))
    rank[a,b]='zero'
q=Q(max(t[4] for t in parts),D)
tail=2*q**K*((K+1)-K*q)/(1-q)**2
require(tail<Q(1,100000))
table('Bounds','A B abs_discriminant levels min_abs_F_scaled min_G_scaled',info)
table('Intervals','A B N left right F_low_scaled F_high_scaled G_low_scaled',parts)
table('Coefficients','A B '+' '.join('a'+str(j) for j in range(1,K+1)),coeffs)
table('Points','A B x y multiple x_of_multiple',prows)
print('Analytic models',len(info),'levels',len(parts),'minima scaled by',S,min(t[-2] for t in info),min(t[-1] for t in info))
print('Cap',q,'tail less than',int(tail*10**12)+1,'trillionths.')
print('Finite-map models 2. Positive rank via nonintegral abscissa',len(prows))
used=set();summary=[];policy=[];traces=[]
for name,h,good,extra,expected in [('good',6,True,17,(112,100,10,2,5)),('raw',5,False,13,(118,109,9,1,2))]:
    for depth in range(1,h+1):
        C=space(depth,good)
        rep={k:v for k,v in C.items() if len(v)>1}
        mixed={k:v for k,v in rep.items() if len({rank[t] for t in v})>1}
        sizes=(sum(map(len,C.values())),len(C),len(rep),len(mixed),sum(map(len,mixed.values())))
        require((len(mixed)>0)==(depth==h))
        summary.append((name,depth,*sizes))
    require(sizes==expected)
    print(name,'models, triples, repeated, mixed, need query',*sizes)
    for key,cell in sorted(C.items()):
        if len(cell)==1:
            traces.append([name,*key,*cell[0],'stop','','',rank[cell[0]]])
            continue
        used.update(cell);lookup={}
        for a,b in cell:
            status=rank[a,b]
            if key in mixed:
                require(disc(a,b)%extra)
                more=counts(a,b,extra)
                require(lookup.setdefault(more,status)==status)
                policy.append([name,*key,extra,more,status,a,b])
                traces.append([name,*key,a,b,'query',extra,more,status])
            else:traces.append([name,*key,a,b,'stop','','',status])
        if key in mixed:print(' ',key,'prime',extra,sorted(lookup.items()))
    def resolves(p):
        return all(all(counts(*x,p)!=counts(*y,p) for x,y in product(v,repeat=2) if rank[x]!=rank[y]) for v in mixed.values())
    require(resolves(extra) and not any(resolves(p) for p in primes if 3<p<extra))
    if good:require(not resolves(13))
    else:require(not resolves(17))
require(used<=set(rank) and len(used)==28)
table('Summary','convention H models triples repeated mixed need_query',summary)
table('Policy','convention N5 N7 N11 query answer status A B',policy)
table('Traces','convention N5 N7 N11 A B action query answer result',traces)
print('All',len(used),'distinct repeated-row models classified. Full lookup covers 154 distinct models.')
# Export a policy that sees only the three answers and an optional fourth answer.
rules=set()
for name,p,q,r,a,b,act,request,answer,value in traces:
    rules.add((name,p,q,r,request or 0,answer or 0,value))
table('Decision','convention N5 N7 N11 request extra_count result',sorted(rules))
print('zero',sum(v=='zero' for v in rank.values()),'positive',sum(v=='positive' for v in rank.values()),'distinct policy rows',len(rules))
