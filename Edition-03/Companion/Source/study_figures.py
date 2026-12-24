"""New figures for the review with Studies 044–045. Coordinates in PDF points."""
from pathlib import Path
from collections import Counter
from math import floor,log10
from functools import lru_cache
import csv
from plates import C,teal,grey,navy,faint,paper,text,rule,circle,arrow
root=Path(__file__).resolve().parent.parent/'Review'/'data'
heights={'twopeaks':156,'map044':248,'intervals':170,'trace':175,'windows045':134}
rust='#963D27'
@lru_cache(None)
def measured():
    counts=Counter();ex={}
    with (root/'peaks044.csv').open() as stream:
        reader=csv.reader(stream);next(reader)
        for p,h,c,d,g,f in reader:
            p=int(p);m=float(h)+float(c);f=float(f)
            if p in [17,27466501]:ex[p]=(m,f)
            if p>17:counts[floor(m*400),floor(f*400)]+=1
    assert sum(counts.values())==104190
    return counts,ex
def plot(c,key,x,y,w,h):
    c.saveState();c.translate(x,y);c.scale(w/502,h/heights[key])
    def tx(x,y,s,size=10,col=navy,a='left',font='S'):text(c,x,y,s,size,font,col,a)
    def ln(x,y,u,v,col=faint,wt=.55):rule(c,x,y,u,v,col,wt)
    def box(x,y,w,h,col):
        c.setFillColor(C(col));c.rect(x,y,w,h,fill=1,stroke=0)
    def num(q,d=2):return f'{q:.{d}f}'.replace('-','−')
    if key=='twopeaks':
        _,ex=measured()
        xx=lambda v:91+398*(v+.025)/.085
        for q in [-.02,0,.02,.04,.06]:
            ln(xx(q),20,xx(q),121,grey if q==0 else '#CDD9DD')
            tx(xx(q),5,num(q),9.4,grey,'center')
        c.setDash(3,2);ln(xx(.0233),20,xx(.0233),121,navy,1.05);c.setDash()
        tx(xx(.0233),128,'Target 0.0233',10.3,navy,'center','M')
        circle(c,7,144,3.5,navy,True);tx(17,140,'Measured history',10)
        circle(c,137,144,3.5,navy);tx(147,140,'Final score',10)
        for p,yy,col in [(17,96,rust),(27466501,48,teal)]:
            a,b=ex[p];xa,xb=xx(a),xx(b)
            tx(1,yy-4,f'p = {p:,}',10.5,navy,'left','M')
            arrow(c,xa,yy,xb-(4 if xb>xa else -4),yy,col)
            circle(c,xa,yy,4,col,True);circle(c,xb,yy,3.8,col)
            tx(xa+(7 if p==17 else -2),yy+9,num(a,6),10.5,col,'left' if p==17 else 'center','M')
            tx(xb-(6 if p==17 else 0),yy-17,num(b,6),10.5,col,'center','M')
            tx((xa+xb)/2,yy+8,('+' if b>a else '')+num(b-a,6),9.8,col,'center','S')
    if key=='map044':
        counts,_=measured()
        xx=lambda v:39+v*1330+33.25
        yy=lambda v:33+v*865
        colors=['#88AAB1','#4A888A','#176261','#062D46']
        tx(4,234,'Final score',10.5,navy,'left','M')
        for k in range(5):
            q=.05*k
            if q<.2:
                ln(xx(q),yy(0),xx(q),yy(.215))
                tx(xx(q),18,num(q),9,grey,'center')
            ln(xx(-.025),yy(q),xx(.195),yy(q))
            tx(34,yy(q)-3,num(q),9,grey,'right')
        for (i,j),n in counts.items():
            assert -10<=i<78 and 0<=j<86
            box(xx(i/400),yy(j/400),1330/400+.04,865/400+.04,colors[0 if n<5 else 1 if n<25 else 2 if n<100 else 3])
        ln(xx(0),yy(0),xx(.195),yy(.195),rust,1.2)
        c.setDash(3,2)
        ln(xx(-.025),yy(.0233),xx(.195),yy(.0233),navy,.92)
        ln(xx(.0233),yy(0),xx(.0233),yy(.215),navy,.92)
        c.setDash()
        tx(185,1,'Measured history',10.5,navy,'center','M')
        tx(352,209,'Peaks per cell',10.4,navy,'left','M')
        for j,v in enumerate(['1–4','5–24','25–99','100 or more']):
            box(352,184-18*j,11,10,colors[j]);tx(370,185-18*j,v,9.9)
        ln(352,115,376,115,rust,1.4);tx(382,111,'No change',10)
        c.setDash(3,2);ln(352,95,376,95,navy,1.1);c.setDash()
        tx(382,91,'Target 0.0233',10)
        tx(352,62,'Above the diagonal',10,teal,'left','M')
        tx(352,47,'Later arrivals add value.',9.6)
        tx(352,26,'Below the diagonal',10,rust,'left','M')
        tx(352,11,'They reduce the score.',9.6)
    if key=='trace':
        with (root/'trace14088.csv').open() as f:
            rows=[(int(a),float(s),float(b)) for a,s,b in list(csv.reader(f))[1:]]
        assert len(rows)==66
        xx=lambda n:39+437*(n-14088)/65
        yy=lambda q:22+1.68*(q+65)
        for z in (0,-20,-40,-60):
            ln(39,yy(z),476,yy(z),navy if not z else faint,.85 if not z else .5)
            tx(32,yy(z)-3,str(z).replace('-','−'),9.6,grey,'right')
        for n in [14088,14107,14125,14143,14153]:
            tx(xx(n),5,f'{n:,}',9.6,navy,'center')
            if n in [14107,14143,14153]:
                c.setDash(2,2);ln(xx(n),21,xx(n),139);c.setDash()
        tx(0,160,'Sums × 10¹⁴',10.5,navy,'left','M')
        for j,col,s,x in [(1,navy,'Retained',150),(2,teal,'Restarted',280)]:
            if j==1:c.setDash(4,2)
            ln(x,164,x+22,164,col,1.6)
            path=c.beginPath()
            for i,row in enumerate(rows):
                (path.lineTo if i else path.moveTo)(xx(row[0]),yy(row[j]))
            c.setLineWidth(1.65);c.setStrokeColor(C(col));c.drawPath(path)
            c.setDash()
            tx(x+28,160,s,10.5,col,'left','M')
            for n in [14107,14143,14149,14153]:
                circle(c,xx(n),yy(rows[n-14088][j]),2.25,col,j==1)
        tx(xx(14107),140,'First prime',9.7,navy,'center','M')
        tx(471,144,'First reversal',9.7,teal,'right','M')
        tx(478,yy(2.53)+1,'+',10,teal,'left','M')
    if key=='intervals':
        with (root/'lengths020.csv').open() as f:
            rows=[(int(a),int(l),int(r)) for a,l,r,n in list(csv.reader(f))[1:] if int(a) in (14,20,114,1628,14088,99937)]
        xx=lambda n:72+log10(n/10)*43
        tx(2,154,'Start',10,navy,'left','M');tx(205,154,'Eligible length · logarithmic scale',10,navy,'center','M')
        tx(493,154,'Inclusive range',10,navy,'right','M')
        for i in range(1,8):
            u=xx(10**i);ln(u,20,u,143)
            tx(u,5,['10','100','1,000','10,000','100,000','1m','10m'][i-1],8.9,grey,'center')
        for j,(a,l,r) in enumerate(rows):
            Y=134-j*21
            tx(3,Y-3,f'{a:,}',10,navy,'left','M')
            ln(xx(l),Y,xx(r),Y,teal,2.0)
            circle(c,xx(l),Y,2.7,teal);circle(c,xx(r),Y,2.7,teal)
            tx(493,Y-3,f'{l:,} to {r:,}',10,navy,'right')
    if key=='windows045':
        with (root/'extension045.csv').open() as f:
            row=next(q for q in csv.DictReader(f) if q['p']=='595876661')
        xx=lambda v:110+308*v/.09
        for k in range(5):
            ln(xx(k*.02),13,xx(k*.02),110)
            tx(xx(k*.02),1,num(k*.02),9,grey,'center')
        for i,(label,k) in enumerate([('Short window','short'),('Wide window','wide'),('Combined','F')]):
            y=94-32*i;a=float(row[k]);col=[rust,'#53888E',navy][i]
            tx(0,y-3,label,10.5,navy,'left','M')
            box(110,y-5,xx(a)-110,10,col)
            tx(496,y-3,num(a,8),10.2,col,'right','M')
        c.setDash(3,2);ln(xx(.0233),13,xx(.0233),113,navy,1.15);c.setDash()
        tx(xx(.0233),120,'Target 0.0233',10,navy,'center','M')
    c.restoreState()

