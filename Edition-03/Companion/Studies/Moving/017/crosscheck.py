from direct import R,H,D,contrast
from collections import Counter
R.append(R[-1]-D(1)/2002) # 1001 = 7*11*13
H.append(sum(R[:1001])/1001)
orig=[D(0)]
for i in range(1,1001):
    orig.append(orig[-1]+contrast(R,H,i)/(1+i))
counts=Counter()
for a in range(1,1001):
    v=R[a-1:]
    h=[v[0]]
    total=b=c=D(0)
    for j in range(1,len(v)):
        total+=v[j-1]
        h.append(total/j)
        if j==1:continue
        n=a+j-2
        x=contrast(v,h,j-1)
        b+=x/(1+n)
        c+=x/j
        triple=orig[n]-orig[a-1],b,c
        assert min(map(abs,triple))>D('1e-50')
        counts[''.join('+' if z>0 else '-' for z in triple)]+=1
assert counts=={'+--':313649,'---':186784,'-+-':67}
print(counts)
