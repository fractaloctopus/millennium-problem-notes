from pathlib import Path
exec(Path('../016/windows.py').read_text().split('# Independent signed')[0])
M=10**16
def pair(l,h,m):return l*M//m,-(-h*M//m)
with open('input.txt','w') as f:
    for n in range(1,N+1):
        l,h=logs(n) if prime[n] else (0,0)
        print(prime[n],*pair(l-S,h-S,S),P[n][0]*M*M//T,-(-P[n][1]*M*M//T),file=f)
with open("log.txt","w") as f:
    for n in range(1,N+1): print(*pair(*logs(n),S),file=f)
