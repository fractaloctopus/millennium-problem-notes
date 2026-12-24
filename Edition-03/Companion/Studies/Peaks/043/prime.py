from math import sqrt,log1p
from pathlib import Path
import csv
D=Path(__file__).resolve().parent
def h(n):
 return log1p(n-1)+1/(2*n)-1/(12*n**2)+1/(120*n**4)-1/(252*n**6)
def mass(a,b):return (b-a)/(2*a*b)
rows=[]
for a,b in zip(csv.DictReader(open(D/'replay.csv')),csv.DictReader(open(D/'compensated.csv')),strict=True):
 p=int(a['p']);assert p==int(b['p'])
 x=(5*p+3)//4;y=(3*p+1)//2
 u,v,A,E,e=map(float,(a[k] for k in ('U','V','A','D','bound')))
 B,F,l,r=map(float,(b[k] for k in ('B','F','left','right')))
 assert l>=0>=r
 m=mass(x,y)
 low=(log1p((y-x)/(x+1))-2*x*m)/(2*(y-1-x))
 harmonic=sum(1/i for i in range(x+1,y+1)) if x<5000 else h(y)-h(x)
 c=(harmonic-2*x*m)/(2*(y-1-x))
 R=abs(u-v)*sqrt(p)/3*(m-low)
 end=abs(u-v)*sqrt(p)/3*max(c-mass(y-1,y),m-mass(x,x+1)-c)
 assert e-1e-8<=end<=R+1e-8
 z=B+A-E
 k=sqrt(p)*(mass(p+1,x)+m/3)
 t=min(R,end)
 lo=z+k*r-t;hi=z+k*l+t
 assert lo<=F+1e-8 and F<=hi+1e-8
 rows.append((p,lo,hi,F,z-t,z-R,k*r,t))
assert len(set(r[0] for r in rows))==len(rows)==104192
print('p low high F exact_anchor_floor old_floor right_adjustment budget')
print('first',rows[:4])
late=[r for r in rows if r[0]>17]
for i in [1,3,4,5]:
 print(i,'minimum',min(late,key=lambda r:r[i]),'failures',sum(r[i]<.0233 for r in late))
print('all misses',len([r for r in rows if r[1]<.0233]),'last misses',[r for r in rows if r[1]<.0233][-4:])
print('last',rows[-1])
