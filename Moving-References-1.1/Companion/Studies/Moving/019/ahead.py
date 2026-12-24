from pathlib import Path
import csv
from fractions import Fraction as F
src=Path('../018/forecast.py').read_text().split('for start,end,cap')[0]
exec(src.replace('N=10000\x27','N=100000\x27'))
assert N==100000
cases=[2563,4310,7133]+[int(row['start']) for row in csv.DictReader(open('exceptions.csv'))]
for a in cases:
    l=u=d=e=r=s=0
    eligible=[]; excluded=[]
    # Restrict to initial composite run. Only advance after checking a proposed arrival.
    for j in range(1,257):
        n=a+j-1
        if j>1:
            if branch(*log[n])[0]:eligible.append(j)
            if F(j+1,n+1)*(1-F(a*a,2*(n-1)**2))<=F(4,a+1):excluded.append(j)
        if prime[n]:break
        _,(l,u,d,e,r,s),_,_=branch(0,0)
    print(a,n,j,excluded,eligible)
