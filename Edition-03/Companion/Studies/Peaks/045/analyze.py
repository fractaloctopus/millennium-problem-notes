import csv
from pathlib import Path
def load(s):
 with open(s) as f:
  r=csv.reader(f);next(r)
  return [tuple(map(float,row)) for row in r]
a=load('scan.csv')
b=load('prior.csv')
old=[r for r in a if r[0]<=4000000000]
assert len(old)==len(b)==104192 and all(x[0]==y[0] for x,y in zip(old,b))
print('max old discrepancy',max(abs(x[i]-y[i-1]) for x,y in zip(old,b) for i in (4,5,6)))
assert all(abs(x[i]-y[i-1])<1e-8 for x,y in zip(old,b) for i in (4,5,6))
assert all(r[1]>=0>=r[2] and abs((2*r[7]+r[8])/3-r[5])<1e-10 and abs(r[6]-.0233-r[5]+r[4])<1e-10 for r in a)
print('all',len(a),'last',a[-1][0])
for name,s in [('old',old[2:]),('new',a[len(old):]),('all after 17',a[2:])]:
 print(name,len(s),'F misses',sum(r[6]<.0233 for r in s))
 print('minimum F',min(s,key=lambda r:r[6]))
 for l,c in [('deficit',[r for r in s if r[4]>0]),('surplus',[r for r in s if r[4]<=0])]:
  print(l,len(c),'future pos',sum(r[5]>0 for r in c),'neg',sum(r[5]<0 for r in c),'mixed arms',sum(r[7]*r[8]<0 for r in c))
  if not c:continue
  f=1.5 if l=='deficit' else .75
  t=min(c,key=lambda r:r[5]/abs(r[4]))
  print('strong misses',sum(r[5]<f*r[4] for r in c),'worst ratio',t[5]/t[4],t)
 print('min absolute need',min(abs(r[4]) for r in s))
print('exceptional',a[:2])
