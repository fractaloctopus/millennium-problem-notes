"""Separate checks on exported files. Pass a pinned ecdata repository as optional argument."""
import sys,csv,hashlib,math
from decimal import Decimal as D, localcontext
from pathlib import Path
def check(x):
    if not x:raise ArithmeticError
def read(name):
    with open(name+'.csv',newline='') as f:return list(csv.reader(f))[1:]
blobs={'00000-09999':'baab5801d7f81e1d5c44f5eb5acf4f1e100bc90b','10000-19999':'2cbac6d752e8ea410b2d48451fcc139ea2324b15','20000-29999':'7e05ddaa47e0e2f61691f8e3afca076aeddba9b5'}
sources={}
if len(sys.argv)>1:
    for key,sha in blobs.items():
        data=(Path(sys.argv[1])/'allcurves'/('allcurves.'+key)).read_bytes()
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha)
        sources[key]=data.decode('ascii').splitlines()
T={}
for a,b,c,label,r,suffix,line in read('Comparison'):
    check((a,b) not in T and (int(r)==0)==(c=='zero'))
    T[a,b]=c
    if sources:
        n,k,i,w,rank,_=sources[suffix][int(line)-1].split()
        check(w==f'[0,0,0,{a},{b}]' and label==n+k+i and rank==r)
for row in read('Traces'):
    check(T[row[4],row[5]]==row[-1])
check(len(T)==154)
print('154 table comparisons passed.', 'Source rows checked.' if sources else 'Bundled extract used.')
# Use Euler criterion for odd p and multiply prime-power coefficients instead of the n recurrence.
M=768
pr=[j for j in range(2,M+1) if all(j%k for k in range(2,math.isqrt(j)+1))]
coeffs={}
for a,b,*seq in read('Coefficients'):
    a,b=int(a),int(b);delta=4*a**3+27*b**2
    out=[1]*(M+1)
    for p in pr:
        ap=0 if p==2 else -sum({0:0,1:1,p-1:-1}[pow(x**3+a*x+b,(p-1)//2,p)] for x in range(p))
        last,current,powp=1,ap,p
        while powp<=M:
            for j in range(powp,M+1,powp):
                if j//powp%p:out[j]*=current
            last,current=current,ap*current-(p*last if 16*delta%p else 0)
            powp*=p
    check(out[1:]==list(map(int,seq)))
    coeffs[a,b]=out[1:]
print(len(coeffs)*M,'Fourier coefficients reproduced')
# This decimal evaluation is a diagnostic. The directed integer enclosures in verify.py supply the proof.
with localcontext() as ctx:
    ctx.prec=44
    pi=D('3.1415926535897932384626433832795028841971694')
    rows=read('Intervals')
    for row in rows:
        a,b,n,l,r,L,U,G=map(int,row);z=(-2*pi/D(n).sqrt()).exp()
        check(l<z*2**24<r)
        f=g=D(0)
        for j,v in enumerate(reversed(coeffs[a,b])):
            f=f*z+v;g=g*z+D(v)/(M-j)
        check(L<=f*10**14<=U and G<=g*10**14)
    print(len(rows),'decimal checks within the integer enclosures')
