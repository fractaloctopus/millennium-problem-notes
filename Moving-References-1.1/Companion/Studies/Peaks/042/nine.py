# Smaller direct replays with independent local sieves and arrays.
import math,sys,csv,numpy as np
def one(p):
 x=(5*p+3)//4;y=(3*p+1)//2
 primes=[]
 for j in range(2,math.isqrt(2*y)+1):
  if all(j%q for q in primes if q*q<=j):primes.append(j)
 def logs(l,h):
  a=np.ones(h-l,dtype=bool)
  for q in primes:
   if q*q>=h:break
   a[max(q*q,((l+q-1)//q)*q)-l::q]=False
  v=np.zeros(h-l);k=np.flatnonzero(a);v[k]=np.log(l+k);return v
 def jumps(l,h):return logs(2*l-1,2*h-1)[::2]-2*logs(l,h)
 flow=np.cumsum(jumps(p+1,y))
 i=np.arange(p+1,y,dtype=float)
 w=math.sqrt(p)/6/i/(i+1)
 k=x-p-1
 inner=3*np.dot(flow[:k],w[:k])
 d=jumps(x,y);d[0]=0
 u=np.maximum(d,0).cumsum();v=np.maximum(-d,0).cumsum()
 U,V=u[-1],v[-1];m=min(U,V)
 B=inner+np.dot(w[k:],flow[k:]-(m/U*u-m/V*v))
 chord=(i[k:]-x)/(y-1-x)
 h=np.dot(w[k:],u-v-(U-V)*chord)
 exact=abs(U-V)*max(w[k:]@chord,w[k:]@(1-chord))
 R=abs(U-V)*math.sqrt(p)/6*(1/x-1/y)
 lower=(math.log1p((y-x)/(x+1))-(y-x)/y)/((y-1-x)*(1/x-1/y))
 safe=R*(1-lower)
 assert exact<=safe+1e-12 and B+h-safe>.0233
 return B,h,exact,safe,B+h-safe
targets={2821733,2821867,2821859,2821909,2821513,2821277,2821771,2821913,2820877}
for a,b in zip(csv.DictReader(open('replay.csv')),csv.DictReader(open('compensated.csv')),strict=True):
 p=int(a['p'])
 if p not in targets:continue
 z=one(p)
 assert abs(z[0]-float(b['B']))<1e-8 and abs(z[1]-float(a['weighted']))<1e-8
 print(p,*[round(v,10) for v in z])
 targets.remove(p)
assert not targets
