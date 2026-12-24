from math import log,log1p,sqrt
from pathlib import Path
import csv
D=Path(__file__).resolve().parent
rows=[]
for a,b in zip(csv.DictReader(open(D/'replay.csv')),csv.DictReader(open(D/'compensated.csv')),strict=True):
 p=int(a['p']);assert p==int(b['p'])
 x=(5*p+3)//4;y=(3*p+1)//2
 u,v,A,E,e=map(float,(a[k] for k in ('U','V','A','D','bound')))
 B,F=float(b['B']),float(b['F'])
 m=1/(2*x)-1/(2*y)
 lower=(log(y+1)-log(x+1)-2*x*m)/(2*(y-1-x))
 allowance=sqrt(p)/3*(m-lower)
 budget=abs(u-v)*allowance
 stable=abs(u-v)*sqrt(p)/6*((y-x)/x/y-(log1p((y-x)/(x+1))-(y-x)/y)/(y-1-x))
 z=B+A-E
 assert abs(stable-budget)<1e-10 and e<=budget+1e-8 and z-budget<=F+1e-8
 rows.append((p,z-budget,F,z,budget,e))
assert len(set(r[0] for r in rows))==len(rows)==104192
late=[r for r in rows if r[0]>17]
print('p, floor, F, B+h, budget, measured radius')
print('all rows',len(rows),'misses',[r for r in rows if r[1]<.0233])
print('after 17',len(late),'min floor',min(late,key=lambda r:r[1]))
print('min F',min(late,key=lambda r:r[2]))
print('last',rows[-1])
print('within 0.001 above target',sum(.0233<=r[1]<.0243 for r in late))
