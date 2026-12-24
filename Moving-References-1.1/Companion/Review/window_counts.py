"""Recompute the two searches of revision 018. Python 3.11+, no data files.
These are decimal checks, not interval enclosures. No later survey is pooled here.
"""
assert __debug__
import math
from collections import Counter
from decimal import Decimal as D,getcontext
getcontext().prec=42
def isprime(n):return n>1 and all(n%i for i in range(2,math.isqrt(n)+1))
N=10000
p=[isprime(n) for n in range(N+1)]
logs=[D(i).ln() if i>0 else D(0) for i in range(N+1)]
incs=[D(0)]+[((logs[n] if p[n] else D(0))-1)/(2*n) for n in range(1,N+1)]
d=[D(0)]
for n in range(1,N+1):
 d.append(((n-1)*d[-1]+incs[n])/(n+1))
def step(a,b):return 2*b*(a-b)
for start,end,length in [(1,1000,1000),(1001,10000,64)]:
 starts={};alerts=Counter();cases=Counter()
 signs=Counter();results=Counter();rev=set()
 for a in range(start,end+1):
  old=control=reset=v=D(0)
  first=None;onset=None
  for j,n in enumerate(range(a,min(a+length,end+1)),1):
   u=((j-1)*v+incs[n])/(j+1)
   k=step(v,u)
   w=D(j+1)/(n+1)
   prev=old;rc=control
   old+=step(d[n-1],d[n])
   control+=w*k;reset+=k
   assert reset<0
   actual=old<0<control
   signs[(old>0,control>0)]+=1
   if actual:rev.add((a,n))
   altinc=((D(0) if p[n] else logs[n])-1)/(2*n) if n>1 else incs[1]
   potential=prev+step(d[n-1],((n-1)*d[n-1]+altinc)/(n+1))<0<rc+w*step(v,((j-1)*v+altinc)/(j+1))
   results[(actual,potential)]+=1
   if first is None and j>=2:
    flag=(j+1)*(logs[n]-1)>2*logs[n]**2
    if flag:alerts[actual]+=1
    if p[n]:cases[flag,actual]+=1
   if first is None and p[n]:first=n
   if actual and onset is None:
    onset=n;starts[a]=n
    assert n==first and not potential
   v=u
 assert (sum(signs.values()),len(rev),len(starts),len(set(starts.values())),results[True,True],results[False,False],alerts[True],alerts[False],sum(cases.values()))==(
  (500500,67,19,6,12,500397,17,29,829) if start==1 else (573984,4038,483,79,1931,567248,480,1960,7912))
 assert cases[True,False]==0
 print('Range',start,end,'windows',sum(signs.values()),'reversals',len(rev),'starts',len(starts),'first primes',len(set(starts.values())))
 print('Both yes',results[True,True],'both no',results[False,False],'differ',results[True,False]+results[False,True])
 print('First primes',sum(cases.values()),'hits',cases[True,True],'misses',cases[False,True],'false alerts at hidden endpoints',alerts[False])
 if start==1:
  print('At start 115',sorted(n for a,n in rev if a==115))
  print('By first prime',sorted(Counter(starts[a] for a,n in rev).items()))
