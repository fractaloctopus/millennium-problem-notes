"""Read only the included data. Run with python3 -B checks.py. No Lean calls."""
from pathlib import Path
from fractions import Fraction as Q
from math import cos,sin,pi,sqrt,fsum,isqrt,log,prod
from collections import Counter
from itertools import product
import json,csv
assert __debug__
D=Path(__file__).resolve().parent/'data'
def read(f):
    return json.loads((D/f).read_bytes())
def rows(f):
    with (D/f).open() as h:
        yield from csv.DictReader(h)

# Prime margins, stored interval numerators over 3 * 10^28
data=list(rows('early.csv'))+list(rows('late.csv'))
assert len(data)==len({r['p'] for r in data})==14878
ok=0
exceptions=[]
L,E=[],[]
S=10**28
for r in data:
    p,a,b,c,d,sign,overlap=map(int,r.values())
    assert a<=b and c<=d and a>d and overlap==1
    assert (a>0 and sign==1) or (b<0 and sign!=1)
    ok+=a>0
    v=isqrt(p*S*S)
    low=min(a*v,a*(v+1))
    high=max(d*v,d*(v+1))
    if not 16*low>-3*S*S>16*high:
        exceptions.append(p)
    if p>=100:
        L.append((low,p))
        E.append((high,p))
assert ok==8417 and exceptions==[5,7,13,17,19,73,83]
assert len(L)==14869 and min(L)[1]==320219 and max(E)[1]==197
print('01 stored peak intervals',len(data),ok,len(data)-ok,len(L),min(L)[0]/(3*S*S),max(E)[0]/(3*S*S))
# Recompute small p without trusting the interval generation.
ps=[n for n in range(2,400) if all(n%k for k in range(2,isqrt(n)+1))]
def V(n,powers):
    def weight(j):
        return fsum(log(p) for p in ps for k in range(1,10 if powers else 2) if p**k<=j)
    return fsum((weight(j)-j)/(j*(j+1)) for j in range(n,2*n))+1/(16*n*n)
def margin(p,w):
    return (2*V((5*p+3)//4,w)+V((3*p+1)//2,w))/3-V(p,w)
peaks=[p for p in range(2,101) if V(p,False)>=max(V(p-1,False),V(p+1,False))]
assert peaks==[int(x['p']) for x in data if int(x['p'])<=100]
for p,r in zip(peaks,data):
    assert abs(margin(p,1)-int(r['direct_lo'])/(3*S))<1e-12
    assert abs(margin(p,1)-margin(p,0)-int(r['delta_lo'])/(3*S))<1e-12
print('01 recomputed through 100',peaks,'p=43 margins',margin(43,False),margin(43,True))
fit=read('polynomials.json')
def pol(c,q):
    return fsum(t*q**j for j,t in enumerate(reversed(c)))
def harmonic(N,k,phi):
    out=[]
    for j in range(2048):
        t=j*pi/1024
        q=fsum(sin(i*t+(phi if i==N else 0))/(2*i) for i in range(1,N+1))
        out.append(100*(prod(cos(pi*pol(c,q)/3) for c in fit.values())-1)*cos(k*t))
    return fsum(out)/1024
err=[]
for r in rows('phase.csv'):
    k,N,a=int(r['k']),int(r['inputs']),int(r['phase_deg'])
    assert Q(-1,4*(N-1)*N)==Q(-1,k*k-1)
    err.append(abs(harmonic(N,k,a*pi/180)-float(r['height_cos_mm'])))
    if a==0:err.append(abs(harmonic(N-1,k,0)-float(r['lower_N_cos'])))
assert len(err)==20 and max(err)<1e-10
print('01 harmonic readbacks',len(err),'max error (mm)',max(err))
# Fluid example by direct gradients, vorticity and Laplacian
for sign in (1,-1):
    a=b=c=12*sign
    def at(x,y):
        u,w=a*sin(y),b*sin(x)-c*cos(x)*sin(y)
        uy,wx,wy=a*cos(y),b*cos(x)+c*sin(x)*sin(y),-c*cos(x)*cos(y)
        vort=(wy,-wx,-uy)
        stretch=(uy*vort[1],0,wx*vort[0]+wy*vort[1])
        return ((u*u+w*w)/2,sum(z*z for z in vort)/2,u*u+(-b*sin(x)+2*c*cos(x)*sin(y))**2,sum(j*k for j,k in zip(vort,stretch)))
    vals=[at(i*pi/8,j*pi/8) for i,j in product(range(16),repeat=2)]
    e,z,d,p=(fsum(col)/len(vals) for col in zip(*vals))
    assert all(abs(u-v)<1e-9 for u,v in zip([e,z,d,p],[90,108,288,432*sign]))
    print('02 E, Z, D, P, derivative',e,z,d,p,p-d)
# No planner code is run. Evaluate the saved trees on every assignment.
diff=Counter()
gains={}
stats=Counter()
for case in read('trees.json'):
    counts=Counter()
    for x in range(4096):
        def bit(i):return (x>>(i-1))&1
        yes=all(any(bit(abs(i))==(i>0) for i in clause) for clause in case['clauses'])
        depths=[]
        for k in ('four','five'):
            tree=case[k]
            j=tree['root']
            used=set()
            while j>=2:
                v,lo,hi=tree['nodes'][j]
                assert v not in used and 1<=v<=12 and 0<=min(lo,hi)<=max(lo,hi)<j
                used.add(v)
                counts[k+' bit5']+=v==5
                j=hi if bit(v) else lo
            assert j==yes
            depths.append(len(used))
            counts[k]+=len(used)
        diff[depths[0]-depths[1]]+=1
    for k in ('four','five'):
        assert counts[k]==case[k]['probes']>=case['optimum']
        stats[k]+=counts[k]
        stats[k+' minima']+=counts[k]==case['optimum']
        stats[k+' states']+=case[k]['states']
        stats[k+' rescoring']+=case[k]['rescores']
    delta=counts['four']-counts['five']
    if delta:gains[case['id']]=delta
    if case['id'].endswith('030'):
        assert Q(delta,counts['five bit5']-counts['four bit5'])==Q(14,47)
        print('03 case 030',dict(counts))
assert list(gains.values())==[448,224,672]
assert [sum(v for i,v in diff.items() if i>0),diff[0],sum(v for i,v in diff.items() if i<0)]==[3576,403144,2880]
print('03 exact read totals, stored minima and work',dict(stats),gains)
# Integral exterior algebra, orientation dx1,dy1,...,dx4,dy4
w=read('weil.json')['coefficients']
def wedge(x,y):
    return sum(a*b*(-1)**sum(i>j for i in I for j in J)
        for key,a in w[x].items() for key2,b in w[y].items()
        for I in [key.split(',')] for J in [key2.split(',')] if len(set(I+J))==8)
pairs=[[wedge(k,j) for j in ('real','imaginary')] for k in ('Z','C','FC')]
assert pairs==[[4,0],[61952,-164736],[-4387328,-333696]]
mu=-7-24j
z=4*(mu-25)*(mu**2-30*mu+625)
assert [z,mu*z]==[complex(*v) for v in pairs[1:]]
(a,b),(c,d)=pairs[1:]
assert a*d-b*c==-743424000000
print('04 paired classes and determinant',pairs,a*d-b*c)
# Binary orbit reduction
for v in range(16):
    orbit={v^a^b^c for a in (0,9) for b in (0,12) for c in (0,6)}
    assert len(orbit)==8 and all(x.bit_count()%2==v.bit_count()%2 for x in orbit)
    for i in range(4):assert len({x&~(1<<i) for x in orbit})==8
assert 4**2+16*0**2==16 and 0**2+16*1**2==16
print('05 all 16 orbit checks passed, equal spacing 4')
def points(n,p):
    return 1+sum((y*y-x**3+432*n*n)%p==0 for x,y in product(range(p),repeat=2))
k=385
n=k**3+1
d=k*k-k+1
x,y=12*d,36*(k-1)*d
assert y*y==x**3-432*n*n
ns=[(p,points(1,p),points(n,p)) for p in [5,7,11,13,17]]
assert ns==[(5,6,6),(7,9,9),(11,12,12),(13,9,21),(17,18,18)]
h=(k-1)//4
xx=Q(3*x*x,2*y)**2-2*x
assert xx==Q(9*d*d-96*d*h*h,4*h*h)
val=(xx.denominator&-xx.denominator).bit_length()-1
for i in range(4):
    xx=(xx**4+8*432*n*n*xx)/(4*(xx**3-432*n*n))
    assert (xx.denominator&-xx.denominator).bit_length()-1==val+2*(i+1)
print('06 example',n,ns,'denominator order at 2P',val)
for turns in (0,1,2):
    assert abs(cos(turns*pi)-(-1)**turns)<1e-14
print('07 endpoint values only. No computational claim about topology.')
