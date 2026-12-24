from math import isqrt
import csv
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
if not __debug__:raise SystemExit("Use Python without optimization")
N=3594641
S=10**36
# Integer bounds on log(a/b) for 1 <= a/b <= 2 via 2*atanh(z).
def logpart(a,b):
    x,y=a-b,a+b
    assert 0<=3*x<=y
    lo,hi=S*x//y,-(-S*x//y)
    L=U=0
    for j in range(40):
        L+=2*lo//(2*j+1)
        U+=-(-2*hi//(2*j+1))
        lo,hi=lo*x*x//(y*y),-(-hi*x*x//(y*y))
    # Remainder <= 2*z^81 / (81*(1-z^2)) < 1/S.
    assert 18*S<8*81*3**81
    return L,U+1
L2,U2=logpart(2,1)
def logs(n):
    k=n.bit_length()-1
    l,u=logpart(n,1<<k)
    return k*L2+l,k*U2+u
prime=bytearray([1])*(N+1)
prime[0:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
    if prime[p]:
        prime[p*p::p]=bytes((N-p*p)//p+1)

l=u=0
M=10**16
def bounds(x,y):return x*M//S,-(-y*M//S)
with TemporaryDirectory(dir='.') as folder:
    folder=Path(folder)
    data=folder/'input'
    with data.open('w') as f:
        for i in range(1,N+1):
            x,y=logs(i) if prime[i] else (0,0)
            l+=x;u+=y
            if i>=10000:assert 19*i*S<=20*l<=20*u<=21*i*S
            if i<=100000:print(prime[i],*bounds(x-S,y-S),file=f)
        for i in range(1,100001):print(*bounds(*logs(i)),file=f)
    print("Theta bounds passed through",N)
    binary=folder/'prefix'
    subprocess.run(['g++','-O2','-fsanitize=signed-integer-overflow','-fno-sanitize-recover=all','prefix.cpp','-o',binary],check=True)
    with data.open() as f:
        output=subprocess.check_output([binary],stdin=f)
    assert output==Path("prefix.csv").read_bytes()
    rows=[list(map(int,r)) for r in list(csv.reader(output.decode().splitlines()))[1:]]
    assert len(rows)==10000 and all(row[0]==a for a,row in enumerate(rows,1))
    print("Verified",sum(r[3] for r in rows),"proposals and",sum(r[1]>0 for r in rows),"nonempty sets")
