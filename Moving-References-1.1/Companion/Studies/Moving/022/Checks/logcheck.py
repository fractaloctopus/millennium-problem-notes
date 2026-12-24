"""Separate prime and logarithm check. CPython decimal.ln is correctly rounded.
For n<=3594641 at 48 significant digits, absolute error < 10^-45. 
After scaling by 10^18 an extra unit on either side of the floor suffices.
Build the prime list using Euler's linear sieve, independent of the archived input.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
import csv, array,sys
getcontext().prec=48
assert __debug__
rows=list(csv.reader(Path(sys.argv[1]).open()))[1:]
end=max(int(row[0])+int(row[3])-1 for row in rows)
M=10**18
N=3594641
composite=bytearray(N+1)
primes=[]
for n in range(2,N+1):
    if not composite[n]:primes.append(n)
    for p in primes:
        u=p*n
        if u>N:break
        composite[u]=1
        if n%p==0:break
lo=hi=0
with open('log-input.txt','w') as f:
    print(end,file=f)
    for n in range(1,N+1):
        pr=n>=2 and not composite[n]
        if pr or n<=end:
            k=int(D(n).ln()*M)
            zl,zh=(k-1,k+2) if n>1 else (0,0)
        if n<=end:print(n,int(pr),zl,zh,file=f)
        if pr:lo+=zl;hi+=zh
        if n>=10000:assert 19*n*M<=20*lo<=20*hi<=21*n*M
print('Theta coverage inclusive 10000 to',N,'via Decimal natural logarithms and linear sieve.',len(primes),'primes. Final bounds times 10^18:',lo,hi)
print('Maximum tested endpoint in prefix table',end)

