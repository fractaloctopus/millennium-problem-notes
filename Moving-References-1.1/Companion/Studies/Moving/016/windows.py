from math import isqrt
from decimal import Decimal as D, getcontext
import json, csv
getcontext().prec=70
N=100000
S=10**36
# Integer bounds on log(a/b) for 1 <= a/b <= 2 via 2*atanh(z).
def logpart(a,b):
    x,y=a-b,a+b
    assert 0<=3*x<=y
    lo,hi=S*x//y,-(-S*x//y)
    L=U=0
    for j in range(40):
        L+=2*lo//(2*j+1)
        U+=-(-2*hi//(2*j+1))
        lo,hi=lo*x*x//(y*y),-(-hi*x*x//(y*y))
    # Remainder <= 2*z^81 / (81*(1-z^2)) < 1/S.
    assert 18*S<8*81*3**81
    return L,U+1
L2,U2=logpart(2,1)
def logs(n):
    k=n.bit_length()-1
    l,u=logpart(n,1<<k)
    return k*L2+l,k*U2+u
prime=bytearray([1])*(N+1)
prime[0:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
    if prime[p]:
        prime[p*p::p]=bytes((N-p*p)//p+1)
P=[(0,0)];steps=[(0,0)]
L=U=0
for n in range(1,N+1):
    if prime[n]:
        a,b=logs(n);L+=a;U+=b
    den=2*n*(n+1)
    d,e=(L-n*S)//den,-((n*S-U)//den)
    a,b=steps[-1]
    vals=[2*u*v for u in (d,e) for v in (a-e,b-d)]
    P.append((P[-1][0]+min(vals),P[-1][1]+max(vals)))
    steps.append((d,e))
T=S*S
def B(start,end):
    return P[end][0]-P[start-1][1],P[end][1]-P[start-1][0]
assert P[1]==(-T//8,-T//8)
# Independent signed readings and their 3-point differences, trial division, no sieve.
r=[D(0)];m=[D(0)];running=D(0)
for i in range(1,1002):
    pr=i>=2 and all(i%q for q in range(2,isqrt(i)+1))
    running+=r[-1]
    m.append(running/i)
    r.append(r[-1]+((D(i).ln() if pr else D(0))-1)/(2*i))
def excess(a,b,c):return (a*a+c*c-2*b*b-(a-b)**2-(b-c)**2)/2
for i in range(1,1001):
    moving=excess(*(r[j]-m[j] for j in (i-1,i,i+1)))
    fixed=excess(*(r[j]-m[i] for j in (i-1,i,i+1)))
    value=2*(moving-fixed)/(i+1)
    lo,hi=B(i,i)
    assert D(lo)/T-D('1e-60')<=value<=D(hi)/T+D('1e-60')
# Signs of all windows from 3 onward via sorted disjoint prefix enclosures.
idx=sorted(range(2,N+1),key=P.__getitem__)
sep=min(P[j][0]-P[i][1] for i,j in zip(idx,idx[1:]))
assert sep>0
rank=[0]*(N+1)
for j,i in enumerate(idx,1):rank[i]=j
tree=[0]*(N+2)
pos=0
for i in range(2,N+1):
    j=rank[i]-1
    while j:
        pos+=tree[j];j-=j&-j
    j=rank[i]
    while j<len(tree):
        tree[j]+=1;j+=j&-j
total=(N-2)*(N-1)//2
print('all windows inside [3,100000]',total,'positive',pos,'negative',total-pos,'gap',sep/T)
print('maximum prefix width',max(u-l for l,u in P)/T)
with open('lengths.csv','w') as f:
    out=csv.writer(f);out.writerow(['length','positive','negative','total','first_positive','first_negative'])
    for w in [1,2,3,4,5,8,10,16,32,64,100,128,256,512,1000,4096,10000,50000]:
        signs=[rank[i+w]>rank[i] for i in range(2,N-w+1)]
        row=[w,sum(signs),len(signs)-sum(signs),len(signs)]+[2+1+signs.index(k) if k in signs else '-' for k in (True,False)]
        out.writerow(row)
        print(*row)
with open('starts.csv','w') as f:
    out=csv.writer(f);out.writerow(['start','positive','negative','last_flip','sample_sum','extension_sign'])
    for start in [2,3,4,5,6,7,8,9,10,11,12,13,20,30,50,100,500,1000,10000,50000,99990]:
        signs=[rank[i]>rank[start-1] for i in range(start,N+1)] if start>2 else [B(2,i)[0]>0 for i in range(2,N+1)]
        lo,hi=B(start,N)
        ext='positive' if lo*32*N>T else 'negative' if hi+max(v*v for v in steps[N])<0 else 'open'
        last=max((start+j for j in range(1,len(signs)) if signs[j]!=signs[j-1]),default='-')
        row=[start,sum(signs),len(signs)-sum(signs),last,(lo+hi)/(2*T),ext]
        out.writerow(row)
        print('start',*row)
for a,b in [(2,2),(3,3),(4,4),(4,5),(8,10),(8,11),(100,109),(1000,1099),(10000,10099),(50000,50099)]:
    print('example',a,b,B(a,b)[0]/T)
print('independent 1000-point check passed')
# Independent inversion count using an ordered merge.
def inversions(xs):
    if len(xs)<2:return xs,0
    mid=len(xs)//2
    a,x=inversions(xs[:mid]);b,y=inversions(xs[mid:])
    i=j=0; out=[];inv=x+y
    while i<len(a) and j<len(b):
        if a[i]<b[j]:
            out.append(a[i]);i+=1
        else:
            assert b[j]<a[i]
            out.append(b[j]);j+=1;inv+=len(a)-i
    return out+a[i:]+b[j:],inv
_,inv=inversions([u for l,u in P[2:]])
assert inv==total-pos
assert all(B(2,i)[0]>0 for i in range(2,N+1))
assert all(B(3,i)[0]>0 for i in range(3,N+1))
assert all(B(20,i)[1]<0 for i in range(20,N+1))
assert all(P[i][1]+T//16<0 for i in range(1,N+1))
print('ordered merge negative count',inv)
print('20 through 41 upper bound plus final step squared', (B(20,41)[1]+max(v*v for v in steps[41]))/T)
with open('earlier.csv','w') as f:
    output=csv.writer(f)
    output.writerow(['start','first_positive_end','lower_integer','upper_integer','denominator'])
    for start in range(2,20):
        end=next(j for j in range(start,N+1) if B(start,j)[0]>0)
        output.writerow([start,end,*B(start,end),T])
        assert all(B(start,j)[1]<0 for j in range(start,end))
        print('positive witness',start,end)
