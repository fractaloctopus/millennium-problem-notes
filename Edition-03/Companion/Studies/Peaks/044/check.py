"""Independent first-window scan, 24 December 2026 UTC. Long double, no interval claims."""
from math import isqrt
import numpy as np,csv
R=np.longdouble
N=5000000
n=3*N+4
s=np.ones(n+1,dtype=bool);s[:2]=False
for j in range(2,isqrt(n)+1):
 if s[j]:s[j*j::j]=False
t=np.zeros(n+1,dtype=R)
q=np.flatnonzero(s);t[q]=np.log(q.astype(R));np.cumsum(t,out=t)
def slope(j):
 r=j.astype(R)
 return t[2*j]-2*t[j]+r/(2*r+1)*(t[2*j+1]-t[2*j])-R('.5')-1/(8*r*(r+1)*(2*r+1))
peaks=[]
for i in range(13,N+1,100000):
 k=np.arange(i,min(i+100000,N+1))
 peaks.extend(k[(slope(k-1)>=0)&(slope(k)<=0)])
p=np.array(peaks)
assert s[p].all()
data=[z for z in csv.DictReader(open('compensated.csv')) if int(z['p'])<=N]
assert list(p)==[int(z['p']) for z in data]
x=(5*p+3)//4;y=(3*p+1)//2
def weighed(kind):
 acc=np.zeros(3*N//2+2,dtype=R)
 for i in range(1,len(acc),100000):
  z=np.arange(i,min(i+100000,len(acc)))
  r=z.astype(R)
  if kind==1:v=t[z]-r
  elif kind==2:v=t[2*z]-2*r
  else:v=np.sqrt(2*r)*np.log(2*r)**2/(8*np.arccos(R(-1)))
  acc[z]=v/(2*r*(r+1))
 np.cumsum(acc,out=acc)
 return np.sqrt(p.astype(R))*((2*acc[x-1]+acc[y-1])/3-acc[p])
def mass(a,b):return (b-a).astype(R)/(2*a.astype(R)*b)
K=np.sqrt(p.astype(R))*(mass(p+1,x)+mass(x,y)/3)
l,r=slope(p-1),slope(p)
past=K*(t[2*p+1]-2*p-(t[2*p]-2*t[p]-r))-2*weighed(1)
future=weighed(2)-K*(t[2*p+1]-2*p)
need=R('.0233')-past+K*r
F=past+future-K*r
floor=past-K*r-K*(t[2*p+1]-2*p)-weighed(3)
diff=abs(F-np.array([z['F'] for z in data],dtype=R))
assert diff.max()<1e-8
f=open('outcomes.csv','w');w=csv.writer(f);w.writerow('p left right past correction future needed F lowerRH'.split())
for row in zip(p,l,r,past,-K*r,future,need,F,floor):
 w.writerow([row[0]]+[format(float(j),'.14g') for j in row[1:-1]]+([format(float(row[-1]),'.14g')] if row[0]>=300 else ['']))
f.close()
print('peaks',len(p),'last',p[-1],'max difference',float(diff.max()))
for a in [19,300,10000,1000000]:
 k=p>=a
 print('from',a,'count',sum(k),'actual misses',sum(F[k]<.0233),'future positive needed',sum(need[k]>0),'negative future',sum(future[k]<0),'past below with correction clearing',sum((past[k]<.0233)&(past[k]-K[k]*r[k]>=.0233)))
 if a>=300:print('RH estimate clears',sum(floor[k]>=.0233),'best lower bound',float(floor[k].max()))
for j in [np.argmin(F[2:])+2,np.argmax(need),np.argmin(future),np.argmax(floor*(p>=300)-1000*(p<300))]:
 print(p[j],*[round(float(v[j]),10) for v in (past,-K*r,future,need,F,floor)])
