from pathlib import Path
import csv
src=Path('../018/forecast.py').read_text().split('for start,end,cap')[0]
exec(src.replace('N=10000\x27','N=100000\x27'))
cases=[2563,4310,7133]+[int(row['start']) for row in csv.DictReader(open('exceptions.csv'))]
def trial(x,y):
    L=l+j*(x-S)//n
    U=u+-(-(j*(y-S))//n)
    den=2*j*(j+1)
    g,h=L//den,-(-U//den)
    low,high=prod(d,e,g,h)
    R=r+low*(j+1)//(n+1)
    V=s+-(-high*(j+1)//(n+1))
    den=2*n*(n+1)
    G,H=(t+x-n*S)//den,-((n*S-T0-y)//den)
    lo,hi=prod(D,E,G,H)
    return (not flag(b+lo,c+hi) and flag(R,V)),(L,U,g,h,R,V,G,H,b+lo,c+hi)
for a in cases:
    t,T0=theta[a-1]
    D,E=steps[a-1]
    b=c=l=u=d=e=r=s=0
    allow=[]
    for j in range(1,65):
        n=a+j-1
        if trial(*log[n])[0]:allow.append(j)
        _,(l,u,d,e,r,s,D,E,b,c)=trial(0,0)
    actual=next(i for i in range(a,a+64) if prime[i])-a+1
    assert [j for j in allow if j<=actual]==([actual] if a<10000 else [])
    print(a,actual,min(allow,default=None),max(allow,default=None),len(allow))
