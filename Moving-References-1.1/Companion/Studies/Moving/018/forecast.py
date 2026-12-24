from pathlib import Path
from collections import Counter
import csv
src=Path('../016/windows.py').read_text()
exec(src.split('# Independent signed')[0].replace('N=100000','N=10000'))
log=[None]+[logs(n) for n in range(1,N+1)]
theta=[(0,0)]
for i in range(1,N+1):
    theta.append(tuple(v+(w if prime[i] else 0) for v,w in zip(theta[-1],log[i])))
def prod(d,e,g,h):
    z=(2*g*(d-h),2*g*(e-g),2*h*(d-h),2*h*(e-g))
    return min(z),max(z)
def flag(l,u):
    assert l<=u and (l>0 or u<0),(a,n,l,u)
    return l>0
def branch(p,q):
    L=l+j*(p-S)//n
    U=u+-(-(j*(q-S))//n)
    den=2*j*(j+1)
    g,h=L//den,-(-U//den)
    low,high=prod(d,e,g,h)
    R=r+low*(j+1)//(n+1)
    V=s+-(-high*(j+1)//(n+1))
    y,z=theta[n-1]
    den=2*n*(n+1)
    low,high=prod(*steps[n-1],(y+p-n*S)//den,-((n*S-z-q)//den))
    A,C=P[n-1]
    A+=low-P[a-1][1];C+=high-P[a-1][0]
    return (not flag(A,C) and flag(R,V)),(L,U,g,h,R,V),A,C
for start,end,cap in [(1,1000,1000),(1001,10000,64)]:
    counts=Counter()
    with open(f'events{end}.csv','w') as f:
        out=csv.writer(f)
        out.writerow('a n length prefix_primes composite_case prime_case cheap actual retained_lo retained_hi reset_lo reset_hi'.split())
        for a in range(start,end+1):
            l=u=d=e=r=s=pc=0
            for j in range(1,min(end-a+1,cap)+1):
                n=a+j-1
                no=branch(0,0)
                yes=branch(*log[n]) if n>1 else no
                p,q=log[n]
                cheap=pc==0 and j>1 and flag((j+1)*(p-S)*S-2*q*q,(j+1)*(q-S)*S-2*p*p)
                call='both' if no[0] and yes[0] else 'prime' if yes[0] else 'composite' if no[0] else 'neither'
                # The endpoint is revealed only after the forecasts.
                result,state,A,C=(no,yes)[prime[n]]
                l,u,d,e,r,s=state
                assert (A,C)==B(a,n)
                counts[call,int(result)]+=1
                if cheap:counts['cheap',int(result)]+=1
                if pc==0 and j>1 and prime[n]:counts['first',int(cheap),int(result)]+=1
                if result:
                    counts['prefix',pc,int(prime[n])]+=1
                if result or cheap or call!='neither':out.writerow([a,n,j,pc,int(no[0]),int(yes[0]),int(cheap),int(result),A,C,r,s])
                pc+=prime[n]
    print(end,counts,flush=True)
