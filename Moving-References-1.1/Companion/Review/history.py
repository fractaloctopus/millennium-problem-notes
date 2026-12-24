"""Check reported results from two archived peak tables. Python 3.11+.
Uses the supplied selected rows. Does not repeat the two full sieves.
"""
import csv
from math import sqrt, log, fsum, isqrt, pi
from collections import Counter
from pathlib import Path
data=Path(__file__).resolve().parent/'data'
assert __debug__
def rows(name):
    with (data/name).open() as f:
        for row in list_wo_header(f):
            yield int(row[0]),*[float(x) if x else None for x in row[1:]]
def list_wo_header(f):
    r=csv.reader(f)
    next(r)
    return r
T=.0233
def check():
    first=Counter(); second=Counter()
    early=iter(rows('peaks044.csv')); small=iter(rows('direct044.csv'))
    last=0; sum44=0; tightest=(1e20,0); worstloss=(-1,0); cross=0; cuts=[]; maxneed=(-100,0)
    minscore=(1,0);bestdiff=0;tail=0
    for p,D,G,F,A,B in rows('extension045.csv'):
        assert p>last and abs(F-T-G+D)<1e-10 and abs((2*A+B)/3-F)<1e-10
        last=p
        if p<=4_000_000_000:
            q,h,c,d,g,f=next(early)
            assert q==p and abs(h+c-T+d)<1e-10 and abs(h+c+g-f)<1e-10 and c>=0
            cross=max(cross,abs(D-d),abs(G-g),abs(F-f))
            sum44+=1
            if p>17:
                x=(5*p+3)//4;y=(3*p+1)//2
                K=sqrt(p)*(.5/(p+1)-1/(3*x)-1/(6*y))
                first.update({'peaks':1,'deficits':d>0,'negative':g<0,'below':f<T,
                    'slope':h<T<=h+c,'literal':d+K>0,'litneg':g+K<0})
                maxneed=max(maxneed,(d,p))
            if p<=5_000_000:
                q,l,r,a,b,u,v,w,m=next(small)
                assert q==p and l>=0 and r<=0
                bestdiff=max(bestdiff,*[abs(y-z) for y,z in zip([a,b,u,v,w],[h,c,g,d,f])])
                if p>=300:
                    tail+=1
                    if m>=T:cuts.append(p)
            if p in (17,27466501,595876661):
                print('p, history + correction, later, score',p,format(h+c,'.11f'),format(g,'.11f'),format(f,'.11f'))
        if p<=17:continue
        new=p>4_000_000_000
        second.update({'peaks':1,'deficits':D>0,'surpluses':D<0,'negative':G<0,'below':F<T,'short fails':A<T,'extension':new,'extra deficits':new and D>0})
        assert G>=(1.5 if D>0 else .75)*D
        if D>0:tightest=min(tightest,(G/D,p))
        elif G<0:worstloss=max(worstloss,(G/D,p))
        minscore=min(minscore,(F,p))
    assert next(early,None)==next(small,None)==None and max(cross,bestdiff)<1e-10
    assert sum44==104192 and first==dict(peaks=104190,deficits=5690,negative=30462,below=0,slope=72,literal=5692,litneg=30445)
    assert second==dict(peaks=132772,deficits=8002,surpluses=124770,negative=38975,below=0,**{'short fails':1749,'extension':28582,'extra deficits':2312})
    assert tail==2659 and cuts==[503] and tightest[1]==maxneed[1]==27466501
    assert minscore[1]==595876661 and worstloss[1]==1497662317
    print('044 after 17',dict(first),'maximum need',maxneed)
    print('Comparisons with 045 and direct 044',cross,bestdiff,'conditional estimate passed',cuts,'of',tail)
    print('045 after 17',dict(second),'minimum score',minscore)
    print('Smallest recovery',tightest,'largest loss share',worstloss,'last peak',last)
    a=list(rows('lengths020.csv'));b=a[:2000]
    assert [t[0] for t in b]==list(range(1,2001))
    assert all((k==0 and l==h==0) or (k>0 and k==h-l+1) for _,l,h,k in a)
    assert sum(t[-1]==0 for t in b)==16
    exits=list(rows('exits021.csv'))
    assert len(a)==len(exits)==2002
    for (aa,l,r,total),(bb,ll,rr,reset,cut,stop,cert,probes) in zip(a,exits):
        assert (aa,l,r)==(bb,ll,rr)
        if total:assert stop==aa+r
    assert sum(e[6] for e in exits)==1985
    assert [e[0] for e in exits if e[2] and not e[6]]==[15]
    print('021 matched all 2002 ranges with 020. Of 1986 nonempty cases, 1985 already had a reset certificate at exit.')
    print('020 all lengths for the first 2000 starts',16,'empty',1984,'one interval')
    for n in [14,20,114,1628,2000,14088,99937]:
        print(n,*next(t[1:3] for t in a if t[0]==n))
def direct(p):
    # Work from log weights, without using either stored history column.
    x=(5*p+3)//4;y=(3*p+1)//2
    def prime(i):return i>=2 and all(i%j for j in range(2,isqrt(i)+1))
    weights=[log(i) if prime(i) else 0. for i in range(2*y+2)]
    def th(i):return fsum(weights[:i+1])
    def raw(i):return th(2*i)-2*th(i)
    def W(fn):return fsum(sqrt(p)*fn(i)/(i*(i+1)*(2 if i<x else 6)) for i in range(p+1,y))
    boundary=th(2*p+1)
    cap=.5+1/(8*p*(p+1)*(2*p+1))-p*weights[2*p+1]/(2*p+1)
    r=raw(p)-cap
    H=W(lambda i:boundary-2*th(i)+2*(i-p)-cap)
    credit=W(lambda i:-r)
    G=W(lambda i:th(2*i)-boundary-2*(i-p))
    F=W(lambda i:raw(i)-raw(p))
    assert abs(F-H-credit-G)<1e-10
    record=next(q for q in rows('peaks044.csv') if q[0]==p)
    assert max(abs(a-b) for a,b in zip([H,credit,T-H-credit,G,F],record[1:]))<1e-10
    if p==503:
        floor=H+credit+W(lambda i:2*p-boundary-sqrt(2*i)*log(2*i)**2/(8*pi))
        assert abs(floor-next(q[-1] for q in rows('direct044.csv') if q[0]==p))<1e-10
    print('Direct p, H, correction, G, F',p,*[format(z,'.10f') for z in [H,credit,G,F]])
if __name__=='__main__':
    check()
    for p in [13,17,19,43,503]:direct(p)

