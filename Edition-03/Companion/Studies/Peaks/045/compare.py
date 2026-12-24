import csv
a=list(csv.reader(open('scan.csv')))[1:]
b=list(csv.reader(open('windows.csv')))[1:]
assert len(a)==len(b)==132774
r=[];maxgap=0
for z,v in zip(a,b):
 p=int(z[0]);assert p==int(v[0])
 l,rt,edge,d,u,f,s,t=map(float,z[1:])
 h,k,c,e,g=map(float,v[1:])
 gap=max(abs(s-c),abs(t-e),abs(f-g),abs(d-.0233+(2*h+k)/3))
 maxgap=max(gap,maxgap)
 assert gap<1e-8
 r.append((p,d,u,f,s,t,h+c,k+e))
print('max difference',maxgap)
for name,s in [('old',r[2:104192]),('new',r[104192:]),('combined',r[2:])]:
 print(name,len(s))
 for j in (4,5):
  print('window',j,'fixed misses',sum(t[j]<t[1] for t in s),'min fixed slack',min((t[j]-t[1],t[0]) for t in s),'own misses',sum(t[j+2]<.0233 for t in s),'min own',min((t[j+2],t[0]) for t in s))
 print('both own fail',sum(max(t[6:])<.0233 for t in s))
 print('strong min slack',min((t[2]-(1.5 if t[1]>0 else .75)*t[1],t[0]) for t in s))
 print('worst example',min(s,key=lambda t:min(t[6:])))
with open('review.csv','w') as f:
 w=csv.writer(f);w.writerow('p needed later F shortLater wideLater shortScore wideScore'.split())
 w.writerows(t for t in r if min(t[6:])<.0233 or t[3]<.0233 or t[0] in (27466501,1497662317,595876661,5657240951,6286482469))

