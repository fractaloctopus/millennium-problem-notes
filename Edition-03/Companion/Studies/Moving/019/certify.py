from pathlib import Path
from fractions import Fraction as F
exec(Path('../016/windows.py').read_text().split('# Independent signed')[0].replace('N=100000','N=7151'))
def mul(x,y):
    v=[i*j for i in x for j in y]
    return min(v),max(v)
def mono(x,c):return (x[0]*c,x[1]*c)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[1],x[1]-y[0]
def display(x):
    # outward decimal endpoints
    return (x[0]*10**8//1,-((-x[1]*10**8)//1))
for a,n in [(2563,2579),(4310,4327),(7133,7151)]:
    assert prime[n] and not any(prime[a:n])
    assert B(a,n)[1]<0
    for move,weight in [(0,0),(1,0),(0,1),(1,1)]:
        d=b=(F(0),F(0))
        for j,i in enumerate(range(a,n+1),1):
            x=mono(logs(n),F(1,S)) if i==n else (F(0),F(0))
            z=mono(add(mono(d,j-1),mono(sub(x,(1,1)),F(1,2*(i if move else a)))),F(1,j+1))
            g=mono(mul(z,sub(d,z)),F(2*(j+1),i+1 if weight else a))
            if i==n:
                vals=[display(mono(v,16*a**3)) for v in [b,g,add(b,g)]]
                assert (vals[-1][0]>0 if move else vals[-1][1]<0)
                print(a,n,move,weight,*vals)
            b=add(b,g);d=z
