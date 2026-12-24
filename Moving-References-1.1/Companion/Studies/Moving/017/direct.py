from decimal import Decimal as D,getcontext
from math import isqrt
import csv
getcontext().prec=65
R=[D(0)]
for i in range(1,1001):
    prime=i>1 and all(i%p for p in range(2,isqrt(i)+1))
    R.append(R[-1]+((D(i).ln() if prime else D(0))-1)/(2*i))
def avg(v):
    return [v[0]]+[sum(v[:i])/i for i in range(1,len(v)+1)]
H=avg(R)
def contrast(v,h,i):
    def E(a,b,c):return (a*a+c*c-2*b*b-(a-b)**2-(c-b)**2)/2
    return 2*(E(*(v[q]-h[q] for q in (i-1,i,i+1)))-E(*(v[q]-h[i] for q in (i-1,i,i+1))))
for row in list(csv.reader(open('comparison.csv')))[1:]:
    a,m=map(int,row[:2])
    v=R[a-1:a+m+1]
    h=avg(v)
    sums=[sum(contrast(R,H,i)/(i+1) for i in range(a,a+m)),
          sum(contrast(v,h,i)/(a+i) for i in range(1,m+1)),
          sum(contrast(v,h,i)/(1+i) for i in range(1,m+1))]
    for j,z in enumerate(sums):
        assert D(row[5+2*j])-10**14<=z*10**72<=D(row[6+2*j])+10**14
    print(a,m,*[f'{z:.10E}' for z in sums])
