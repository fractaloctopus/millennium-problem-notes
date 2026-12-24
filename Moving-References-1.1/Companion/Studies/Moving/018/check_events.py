from decimal import Decimal as D,getcontext
from math import isqrt
from collections import Counter
import csv
getcontext().prec=55
pr=[i>1 and all(i%q for q in range(2,isqrt(i)+1)) for i in range(10002)]
R=[D(0)]
for i in range(1,10002):
    R.append(R[-1]+((D(i).ln() if pr[i] else D(0))-1)/(2*i))
def contrast(v,h,i):
    def E(a,b,c):return (a*a+c*c-2*b*b-(a-b)**2-(c-b)**2)/2
    return 2*(E(*(v[q]-h[q] for q in (i-1,i,i+1)))-E(*(v[q]-h[i] for q in (i-1,i,i+1))))
H=[R[0]]
total=D(0)
for i in range(1,10002):
    total+=R[i-1];H.append(total/i)
A=[D(0)]
for i in range(1,10001):A.append(A[-1]+contrast(R,H,i)/(i+1))
for start,end,cap in [(1,1000,1000),(1001,10000,64)]:
    rows=[list(map(int,r)) for r in list(csv.reader(open(f'events{end}.csv')))[1:]]
    target={(r[0],r[1]):r for r in rows if r[7]}
    found={}
    first={}
    with open(f'confirmed{end}.csv','w') as f:
        out=csv.writer(f)
        out.writerow('start end length first_prime initial_composites primes guaranteed_before_last retained reset'.split())
        for a in range(start,end+1):
            v=R[a-1:min(end,a+cap-1)+2]
            h=[v[0]]
            total=b=D(0)
            ps=[]
            for j in range(1,len(v)):
                total+=v[j-1];h.append(total/j)
                if j==1:continue
                n=a+j-2
                if pr[n]:ps.append(n)
                b+=contrast(v,h,j-1)/j*(D(j)/(n+1))
                old=A[n]-A[a-1]
                assert min(abs(b),abs(old))>D('1e-45')
                if b>0 and old<0:
                    row=target[a,n]
                    for i,z in [(8,old),(10,b)]: assert row[i]-10**28 <= z*10**72 <= row[i+1]+10**28
                    sure=row[4]*row[5]
                    found[a,n]=ps[0]
                    first.setdefault(a,n)
                    assert first[a]==ps[0]
                    out.writerow([a,n,j-1,ps[0],ps[0]-a,len(ps),sure,old,b])
    assert found.keys()==target.keys()
    print(end,len(found),len(first),min(p-a for a,p in first.items()),max(p-a for a,p in first.items()),len(set(first.values())),Counter(found.values()).most_common(6))
    print('first vs later',Counter((n==first[a],r[4]*r[5]) for (a,n),r in target.items()))
    print('first prime alerts',Counter((r[6],r[7]) for r in rows if r[3]==0 and r[2]>1 and r[5]))
    print('prediction before any readings if all prefix composite and end prime',Counter((r[6],r[7]) for r in rows if r[3]==0 and r[2]>1 and pr[r[1]]))
