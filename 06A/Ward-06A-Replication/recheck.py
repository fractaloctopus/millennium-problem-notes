"""Second numerical check for Ward 06A, supplement 2. Python 3.10+.
Run python3 -I -B recheck.py in the extracted folder.
Checks the packaged files against SHA256SUMS, then replays the calculations.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, gcd
from pathlib import Path
import csv, hashlib, json
if not __debug__:
    raise RuntimeError('Assertions must be enabled.')
K, S = 768, 10**25
def read(folder, name):
    with (folder / (name+'.csv')).open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f))
def curve(r): return int(r['A']), int(r['B'])
def disc(e):
    a,b=e
    return 16*abs(4*a**3+27*b*b)
def ceiling(num, den): return -((-num)//den)
def point_witness(r):
    a,b=curve(r)
    x,y=Q(r['x']),Q(r['y'])
    times=int(r['multiple'])
    assert times in (1,2,4) and y*y==x**3+a*x+b
    while times>1:
        slope=(3*x*x+a)/(2*y)
        u=slope*slope-2*x
        x,y=u,slope*(x-u)-y
        assert y*y==x**3+a*x+b
        times//=2
    assert x.denominator>1 and x==Q(r['x_of_multiple'])
    return curve(r)
@lru_cache(None)
def squares(p): return Counter(y*y%p for y in range(p))
@lru_cache(None)
def count(e,p):
    a,b=e
    roots=squares(p)
    return 1+sum(roots[(x**3+a*x+b)%p] for x in range(p))
def domain(h,good):
    return {(a,b) for a in range(-h,h+1) for b in range(-h,h+1)
            if disc((a,b)) and (not good or gcd(disc((a,b)),385)==1)}
def triple(e): return tuple(count(e,p) for p in (5,7,11))
primes=[p for p in range(2,K+1) if all(p%d for d in range(2,isqrt(p)+1))]
def series(e):
    # Multiply each inverse Euler polynomial into the previous product.
    v=[0,1]+[0]*(K-1)
    for p in primes:
        ap=p+1-count(e,p)
        good=disc(e)%p!=0
        if not good: assert abs(ap)<=1
        for k in range(1,K//p+1):
            v[p*k]+=ap*v[k]
            if good and k%p==0: v[p*k]-=p*v[k//p]
    return v[1:]
def atan_recip(d):
    # Partial sums through terms 35 and 36 bracket atan(1/d).
    term=lambda j: Q((-1)**j,(2*j+1)*d**(2*j+1))
    low=sum(term(j) for j in range(36))
    return low,low+term(36)
a,b=atan_recip(5)
c,d=atan_recip(239)
pi_lo,pi_hi=16*a-4*d,16*b-4*c
assert Q(314159,100000)<pi_lo<pi_hi<Q(314160,100000)
@lru_cache(None)
def exp_interval(n):
    # Enclose t=2*pi/(16*sqrt(n)). Taylor bounds on exp(-t), then four squares.
    s=isqrt(n*S*S)
    t0=2*pi_lo*S/(16*(s+1))
    t1=2*pi_hi*S/(16*s)
    assert 0<t0<t1<1
    def taylor(t,m):
        u=Q(1)
        for j in range(m,0,-1): u=1-u*t/j
        return u
    lo=taylor(t1,25)*S
    hi=taylor(t0,24)*S
    l=lo.numerator//lo.denominator
    h=ceiling(hi.numerator,hi.denominator)
    for i in range(4): l,h=l*l//S,ceiling(h*h,S)
    assert 0<l<h<S
    return l,h
def bounded_sums(coef,l,h):
    # Sum outward-rounded intervals for a_n z^(n-1) and a_n z^(n-1)/n.
    x=y=S
    fl=fh=gl=0
    for j,a in enumerate(coef,1):
        u,v=(a*x,a*y) if a>=0 else (a*y,a*x)
        fl+=u
        fh+=v
        gl+=u//j
        x,y=x*l//S,ceiling(y*h,S)
    return min(abs(fl),abs(fh)) if fl*fh>0 else 0,gl
def divisors(n):
    divs=set()
    for k in range(1,isqrt(n)+1):
        if n%k==0: divs.update((k,n//k))
    return divs

def review(folder):
    result={}
    for line in (folder/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest, name=line.split(None,1)
        if Path(name).name != name or hashlib.sha256((folder/name).read_bytes()).hexdigest()!=digest:
            raise ValueError('Checksum mismatch for '+name)
    all_models=domain(6,True)|domain(5,False)
    points=read(folder,'Points')
    pos={point_witness(r) for r in points}
    assert pos<=all_models and len(pos)==len(points)==92
    maps={(-4,0),(4,0)}
    other=all_models-pos-maps
    assert len(other)==60 and {(-1,0),(1,0)}<=other
    # Map identity after clearing denominators:
    # (x^2+A)(x^2-A)^2 = (x^2+A)^3 - 4 A x^2(x^2+A).
    for A,_ in maps:
        for x in range(7):
            t=x*x+A
            assert t*(x*x-A)**2==t**3-4*A*x*x*t
        assert (-A//4,0) in other
    coeff=read(folder,'Coefficients')
    table={curve(r):[int(r['a'+str(j)]) for j in range(1,K+1)] for r in coeff}
    assert set(table)==other and len(coeff)==60
    check=read(folder,'Intervals')
    historic={(curve(r),int(r['N'])):r for r in check}
    assert len(check)==len(historic)==1477
    mf=mg=10*S
    seen=set()
    cap=Q(8086657,8388608)
    for e in sorted(other):
        D=disc(e)
        assert all(D%(p**12) for p in primes if p**12<=D) and D<K**12
        vec=series(e)
        assert vec==table[e]
        for n in divisors(D):
            row=historic[e,n]
            seen.add((e,n))
            l,h=exp_interval(n)
            assert Q(int(row['left']),2**24)<=Q(l,S)<Q(h,S)<=Q(int(row['right']),2**24)<=cap
            f,g=bounded_sums(vec,l,h)
            mf,mg=min(mf,f),min(mg,g)
    assert seen==set(historic)
    tail=2*cap**K*((K+1)-K*cap)/(1-cap)**2
    assert tail<Q(27,10**9) and Q(mf,S)>Q(387,100000) and Q(mg,S)>Q(444,1000)
    result.update(positive_witnesses=len(pos),finite_maps=len(maps),analytic_models=len(other),
      coefficients=len(other)*K,divisor_pairs=len(seen),min_abs_F_lower=str(Q(mf,S)),
      min_G_lower=str(Q(mg,S)),tail_upper='27/1000000000')
    # First compare to published labels only after computing our own.
    label={e:'positive' if e in pos else 'zero' for e in all_models}
    comp=read(folder,'Comparison')
    assert len(comp)==len(all_models)==154 and {curve(r) for r in comp}==all_models
    for r in comp:
        assert r['certificate']==label[curve(r)] and (int(r['table_rank'])==0)==(r['certificate']=='zero')
    traces,decisions=set(),set()
    for mode,lim in [('good',6),('raw',5)]:
        def classes(h):
            buckets=defaultdict(list)
            for e in domain(h,mode=='good'): buckets[triple(e)].append(e)
            return buckets
        def mixed(group): return len({label[e] for e in group})>1
        assert not any(mixed(g) for g in classes(lim-1).values())
        groups=classes(lim)
        conflict={t:g for t,g in groups.items() if mixed(g)}
        assert conflict
        def solves(p):
            for g in conflict.values():
                if any(disc(e)%p==0 for e in g): return False
                if any(count(e,p)==count(j,p) and label[e]!=label[j] for e in g for j in g):return False
            return True
        prime=next(p for p in (5,7,11,13,17) if solves(p))
        assert prime==(17 if mode=='good' else 13)
        for t,g in groups.items():
            for e in g:
                q=prime if t in conflict else 0
                val=count(e,q) if q else 0
                decisions.add((mode,*t,q,val,label[e]))
                traces.add((mode,*t,*e,'query' if q else 'stop',q,val,label[e]))
        pop=domain(lim,mode=='good')
        result[mode]=dict(H=lim,models=len(pop),zero=len(pop-pos),triples=len(groups),
          ambiguous_triples=len(conflict),fourth_prime=prime,models_needing_count=sum(map(len,conflict.values())))
    def rows(file):
        data=read(folder,file)
        out={tuple(int(v or 0) if k not in {'convention','result','action'} else v for k,v in r.items()) for r in data}
        assert len(out)==len(data)
        return out
    assert traces==rows('Traces') and decisions==rows('Decision')
    result.update(decisions=len(decisions),traces=len(traces),distinct_models=len(all_models),zero_labels=len(all_models-pos))
    return result

if __name__=='__main__':
    print(json.dumps(review(Path(__file__).resolve().parent),indent=2,sort_keys=True))
