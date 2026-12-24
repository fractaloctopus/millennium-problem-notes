from pathlib import Path
old=Path('../016')
exec((old/'windows.py').read_text().split('# Independent signed')[0])
W=[(0,0)]+[logs(i) if prime[i] else (0,0) for i in range(1,N+1)]
def sign(l,u):
    assert l<=u
    if l>0:return '+'
    if u<0:return '-'
    raise ArithmeticError((l,u))
from collections import Counter
counts=Counter()
first={}
with open('comparison.csv','w') as f:
    out=csv.writer(f)
    out.writerow(['start','length','retained','reset_original_weight','reset_local_weight','retained_lo','retained_hi','control_lo','control_hi','local_lo','local_hi'])
    for a in range(1,N+1):
        l=u=d=e=x=y=r=s=0
        for j in range(1,min(N-a+1,max(8,1001-a))+1):
            n=a+j-1
            p,q=W[n]
            l+=j*(p-S)//n
            u+=-(-(j*(q-S))//n)
            den=2*j*(j+1)
            g,h=l//den,-(-u//den)
            vals=[2*v*z for v in (g,h) for z in (d-h,e-g)]
            d,e=g,h
            low,high=min(vals),max(vals)
            x+=low;y+=high
            r+=low*(j+1)//(n+1);s+=-(-high*(j+1)//(n+1))
            b,c=B(a,n)
            flags=sign(b,c)+sign(r,s)+sign(x,y)
            assert flags[-1]=='-'
            if n<=1000:counts['triangle',flags]+=1
            if a>=3 and j<=8:counts[j,flags]+=1
            if flags not in first or (a in [1,2,3,4,20] and j in [1,2,8,32]):
                out.writerow([a,j,*flags,b,c,r,s,x,y])
            first.setdefault(flags,(a,j))
print(counts,first)
print('denominator',T)
