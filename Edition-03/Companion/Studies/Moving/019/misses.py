from decimal import Decimal as D, getcontext
getcontext().prec=60
from math import isqrt
def prime(i):return i>1 and all(i%j for j in range(2,isqrt(i)+1))
theta=[D(0)]
for i in range(1,7152):theta.append(theta[-1]+(D(i).ln() if prime(i) else 0))
for a,n in [(2563,2579),(4310,4327),(7133,7151)]:
    assert prime(n) and all(not prime(i) for i in range(a,n))
    m=n-a+1
    print(a,n,m,"L",float(D(n).ln()))
    for move,weight in [(0,0),(1,0),(0,1),(1,1)]:
        d=b=D(0)
        for j in range(1,m+1):
            i=a+j-1
            x=D(n).ln() if i==n else D(0)
            z=((j-1)*d+(x-1)/(2*(i if move else a)))/(j+1)
            g=2*z*(d-z)*(j+1)/(i+1 if weight else a)
            if i==n:
                print(move,weight,*[f'{v*16*a**3:.10f}' for v in (b,g,b+g)])
                if move and weight:
                    q=n*(m+1)
                    center=1-2*n*(m-1)*d+q*d
                    radius=D(q)*(d*d+2*b*(n+1)/(m+1)).sqrt()
                    print("band",float(center-radius),float(center+radius))
            b+=g;d=z
    old=lambda i:(theta[i]-i)/(2*i*(i+1))
    print('retained cap',float(old(a-1)**2-old(n)**2))
