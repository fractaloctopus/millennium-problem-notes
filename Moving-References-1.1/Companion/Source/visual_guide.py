from pathlib import Path as P
import os,sys,json,csv
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
D=P(__file__).resolve().parent.parent.parent
sys.path.insert(0,str(D/'Companion/Source'))
import ward_style as s
from ward_style import NAVY as N, TEAL as T, RUST as R,MUTED as M
root=D/'Companion/Studies/Moving/022'
def load(f):return list(csv.DictReader((root/f).open()))
pts=[[float(a[b+k]) if k!='pass' else int(a[b+k]) for b in ['observed_','proposed_'] for k in ('S','B','pass')] for a in load('at115.csv')]
data=[]
for a,b in zip(load('study.csv'),load('numerical/prefix.csv'),strict=True):
 assert int(a['start'])==int(b['start'])==len(data)+1
 data.append([int(a['first_length']),int(a['last_length']),int(b['checked_through'])])
assert len(data)==10000 and len(pts)==17 and sum(l>0 for _,l,c in data)==9984 and [i+1 for i,(_,l,c) in enumerate(data) if 0<l<c]==[15]
assert all((x<0<y)==v and (u<0<w)==r for x,y,v,u,w,r in pts)
c=Canvas(str(D/'Visual-guide.pdf'),pagesize=(612,864))
c.setTitle('Moving References 1.1 | Two questions about the interval');c.setAuthor('James Ward')
s.frame(c,'Moving references   /   Visual guide','24 Dec 2026','Version 1.1','Working paper   /   24 December 2026',1,1,'25587172','DOI')
def tx(x,y,t,sz=11,f='WardR',color=N,**kw):s.mark(c,x,y,t,sz,f,color,**kw)
def rect(x,y,w,h,color):c.setFillColor(HexColor(color));c.rect(x,y,w,h,fill=1,stroke=0)
def tag(y,l,r):
 tx(55,y,l,9,'WardM',T,tracking=1);tx(557,y,r,9,'WardM',M,right=True)
tag(779,'01   /   START AT 115','Paper, pp. 13–14')
tx(55,742,'Did I keep the prime at 127?',25,'WardB')
tx(55,714,'At 130 the two rows give different answers. What did I carry forward?',12)
rect(55,569,502,122,'#F2F6F5')
rect(460,569,40,122,'#F3E5DF')
tx(70,666,'Endpoint',10,'WardM',M)
for i,name in enumerate(['Keep the primes','Try one arrival']):tx(70,630-i*36,name,11,'WardM',N)
for i,n in enumerate(range(123,132)):
 x=200+i*40
 tx(x+8,666,str(n),9.5,'WardM',R if n==130 else M,right=True)
 for k in range(2):
  yes=pts[n-115][2+3*k];c.setLineWidth(1.25);c.setStrokeColor(HexColor(T if yes else M));c.setFillColor(HexColor(T));c.circle(x,633-k*36,5,stroke=1,fill=yes)
tx(55,548,'Filled circles pass both sign tests. An open circle means at least one test failed.',9.6,'WardS',M)
tx(55,516,'In the top row I kept 127. In the bottom row I took it out and tried a single arrival at 130.',11.5)
tx(55,497,'The top row loses the reversal and gets it back at 131. Only the bottom row has to stay in one run.',11.5)
s.rule(c,465,'#A5B5BC',.6)
tag(437,'02   /   ONE PROPOSED ARRIVAL','Paper, pp. 15–16')
tx(55,400,'Where can I stop checking for a gap?',23,'WardB')
tx(55,372,'I still start at 115. This time I count lengths, including the starting position.',12)
f,l,k=data[114]
assert (f,l,k)==(11,1930,111)
def xp(n):return 65+472*(n-1)/1930
rect(65,291,472,12,'#DFE7EA')
rect(xp(f),291,xp(l)-xp(f),12,T)
rect(xp(k)-1.5,282,3,30,R)
for x,y,txt,co,right in [(xp(f)-5,320,'First pass   11',T,False),(xp(k)-2,259,'Cut   111',R,False),(541,320,'Last pass   1,930',T,True)]:
 tx(x,y,txt,10.4,'WardM',co,right=right)
tx(55,223,'I checked every length through 111. From there, a failure would be permanent. But 111 passed.',11.5)
tx(55,204,'Finding where the run ended was a separate calculation. Length 1,930 passed. Length 1,931 failed.',11.5)
rect(55,117,502,60,'#F2F6F5')
tx(69,153,'Which number am I reading?',10,'WardM',T)
tx(69,132,'At start 115, length 111 ends at 225. I count 115 itself as the first reading.',11.2)
tx(55,86,'Study 022    /    at115.csv, numerical/prefix.csv and study.csv',9,'WardM',M)
c.showPage();c.save()
