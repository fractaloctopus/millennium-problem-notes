"""Additional checks for the written edition. Standard library only."""
from math import log, isqrt, fsum
from fractions import Fraction as F
from pathlib import Path
import json
assert __debug__
def a(n):
    return log(n) if n>=2 and all(n%j for j in range(2,isqrt(n)+1)) else 0.0
theta=[0.0]
for n in range(1,2005):theta.append(theta[-1]+a(n))
def v(n):
    return fsum((theta[j]-j)/(j*(j+1)) for j in range(n,2*n))+1/(16*n*n)
def slope(n):return 2*n*(n+1)*(v(n+1)-v(n))
def jump(n):
    return -2*a(n)+n*a(2*n-1)/(2*n-1)+n*a(2*n+1)/(2*n+1)+3/(4*(n*n-1)*(4*n*n-1))
err=max(abs(slope(n)-slope(n-1)-jump(n)) for n in range(2,1001))
assert err<1e-7
print('01 normalized slope jump, n=2 to 1000, maximum absolute roundoff',err)
t=json.loads((Path(__file__).parent/'data'/'trees.json').read_bytes())
assert sum(y['five']['rescores']-y['four']['rescores'] for y in t)==657498
assert 489*1344 < 657498 < 490*1344
print('03 first break-even under the stipulated price',490)
for n in (2,6,11):
    print('05',n,'faces, lower and upper',*[float(3+i*F(n,512)) for i in (-1,1)])
