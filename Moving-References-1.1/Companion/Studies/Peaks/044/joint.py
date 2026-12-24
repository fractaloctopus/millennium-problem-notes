import csv
from pathlib import Path
def load(name):
 return [list(map(float,r)) for r in list(csv.reader(open(name)))[1:]]
r=load('joint.csv')
assert len(r)==104192
direct=list(csv.DictReader(open('outcomes.csv')))
assert len(direct)==2674
errs=[]
for a,b in zip(r,direct):
 assert int(a[0])==int(b['p'])
 errs.append(max(abs(v-float(b[k])) for v,k in zip(a[1:],['past','correction','needed','future','F'])))
print('max disagreement',max(errs))
assert max(errs)<1e-8
assert all(a[2]>=0 and abs(a[3]+a[1]+a[2]-.0233)<1e-9 for a in r)
for lo in [19,5000001,1000000000]:
 a=[v for v in r if v[0]>=lo]
 print(lo,len(a),'past+credit insufficient',sum(v[3]>0 for v in a),'negative future',sum(v[4]<0 for v in a),'slope rescued',sum(v[1]<.0233<=v[1]+v[2] for v in a),'F misses',sum(v[5]<.0233 for v in a))
 print('most needed',max(a,key=lambda v:v[3]))
 print('closest among positive needs',min((v for v in a if v[3]>0),key=lambda v:v[5]))
print('min abs need',min(abs(v[3]) for v in r))
from math import sqrt
a=[v for v in r if v[0]>17]
def K(p):
 x=(5*p+3)//4;y=(3*p+1)//2
 return sqrt(p)*(1/(2*(p+1))-1/(3*x)-1/(6*y))
print('literal length centering: positive needs, negative later sums',sum(v[3]+K(v[0])>0 for v in a),sum(v[4]+K(v[0])<0 for v in a))
