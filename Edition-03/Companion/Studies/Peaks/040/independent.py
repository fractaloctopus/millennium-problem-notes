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
 first=jumps(x,x+1)[0];u=v=a=b=z=wt=0.
 for l in range(x,y,150000):
  h=min(y,l+150000);d=jumps(l,h)
  if l==x:d[0]=0
  up=u+np.cumsum(np.maximum(d,0));dn=v+np.cumsum(np.maximum(-d,0))
  u=up[-1];v=dn[-1];i=np.arange(l,h,dtype=float)
  q=math.sqrt(p)/6/i/(i+1)
  a+=(q*up).sum();b+=(q*dn).sum();wt+=(q*((i-x)/(y-1-x))).sum()
  z+=(up-dn).sum()
 m=min(u,v);aa=a-wt*u;bb=b-wt*v
 exact=(m/u if u else 0)*aa-(m/v if v else 0)*bb
 aligned=z/(y-x)-(u-v)/2
 return first,aligned+first/2,aligned,aa-bb,exact
targets={13,17,19,1178017,4051867,11182219,21912829}
for r in csv.DictReader(open('replay.csv')):
 p=int(r['p'])
 if p not in targets:continue
 v=one(p)
 for k,t,tol in zip(['first','raw','aligned','weighted','corrected'],v,[1e-8,1e-4,1e-4,1e-9,1e-9]):assert abs(float(r[k])-t)<tol,(p,k,t,r[k])
 print(p,*v);targets.remove(p)
 if not targets:break
assert not targets
