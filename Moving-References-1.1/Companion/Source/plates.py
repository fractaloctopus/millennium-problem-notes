"""Figures for the seven notes. All coordinates are in PDF points."""
from math import pi, sin, cos, atan2
from reportlab.lib.colors import HexColor as C
ink='#11191F'
teal='#00534F'
navy='#102541'
grey='#334552'
faint='#A5B5BC'
paper='#FFFFFF'
accent='#467C79'
def text(c,x,y,s,sz=10,f='S',col=ink,al='left',spacing=0):
    w=c.stringWidth(s,f,sz)+(len(s)-1)*spacing
    x-={'left':0,'right':w,'center':w/2}[al]
    p=c.beginText(x,y)
    p.setFillColor(C(col))
    p.setFont(f,sz)
    p.setCharSpace(spacing)
    p.textOut(s)
    p.setCharSpace(0)
    c.drawText(p)
    return w
def rule(c,x1,y1,x2,y2,col=faint,wt=.6):
    c.setStrokeColor(C(col))
    c.setLineWidth(wt)
    c.line(x1,y1,x2,y2)
def circle(c,x,y,r=3,col=navy,open=False):
    c.setStrokeColor(C(col))
    c.setLineWidth(1.25)
    c.setFillColor(C(paper if open else col))
    c.circle(x,y,r,stroke=1,fill=1)
def arrow(c,x,y,u,v,col=teal):
    rule(c,x,y,u,v,col,1.45)
    t=atan2(v-y,u-x)
    for delta in (-.45,.45):rule(c,u,v,u-7*cos(t+delta),v-7*sin(t+delta),col,1.5)
def device(c,x,y):
    c.saveState()
    c.translate(x,y)
    c.setStrokeColor(C(teal))
    c.setLineWidth(.74)
    for j in range(3):
        c.ellipse(-8,-3.25,8,3.25)
        c.rotate(60)
    c.restoreState()
def plate(c,key,x,y,w,h):
    c.saveState()
    c.translate(x,y)
    c.scale(w/502,h/116)
    def t(x,y,s,col=ink,a='center',size=10.4,face='S'):
        text(c,x,y,s,size,face,col,a)
    def l(x,y,u,v,col=faint,wt=.65):rule(c,x,y,u,v,col,wt)
    if key=='separator':
        pos=lambda a: 21+459*(a+.08)/.045
        l(21,45,480,45,grey)
        for k in range(-8,-3):
            p=pos(k/100)
            l(p,41,p,50,grey)
            t(p,23,'−0.0'+str(-k),grey,size=9.2)
        for a,s,col,dy,label in [(-.074282667,'−0.074283',navy,78,'Highest correction E'),(-.0625,'−0.062500',teal,92,'Threshold'),(-.0390269465,'−0.039027',navy,78,'Lowest restored L')]:
            p=pos(a)
            l(p,45,p,dy-6,col,1)
            circle(c,p,45,3.6,col,a==-.0625)
            t(p,dy,s,col,face='B')
            t(p,dy+14,label,col,size=9.2)
    elif key=='flow':
        x0=116
        sc=.425
        z=x0+720*sc
        for i in [-720,-432,-288,0,144]:
            p=z+sc*i
            l(p,16,p,91,grey if i==0 else faint)
            t(p,2,str(i).replace('-','−'),grey,size=9.5)
        for row,name,v,col in [(77,'Positive field',144,teal),(35,'Reversed field',-720,navy)]:
            t(0,row-3,name,col,'left',10.3,'M')
            arrow(c,z-288*sc,row,z+sc*v,row,col)
            circle(c,z-288*sc,row,3.3,col,True)
            t(z+sc*(v-288)/2,row+7,'+432' if v>0 else '−432',col,face='M')
        t(z-sc*288,101,'Common loss',grey,size=9.4)
    elif key=='reads':
        for i,(name,k) in enumerate([('030',448),('056',224),('093',672)]):
            yy=91-i*33
            t(4,yy-3,'Case '+name,ink,'left',10.2,'M')
            l(75,yy,450,yy,faint)
            a=75+375*k/672
            l(75,yy,a,yy,navy,3)
            circle(c,a,yy,3.4,teal)
            t(a+11,yy-3,str(k),teal,'left',10.8,'B')
    elif key=='weil':
        cx,cy=104,17
        l(35,cy,219,cy,grey)
        l(cx,4,cx,113,grey)
        arrow(c,cx,cy,cx-7*3.65,cy+24*3.65,teal)
        arrow(c,cx,cy,cx+16*3.65,cy,navy)
        t(cx-31,97,'FC',teal,'right',11,'B')
        t(cx+66,cy-3,'GC',navy,'left',11,'B')
        t(cx+7,105,'JC',grey,'left',9,'I')
        t(cx+101,cy+7,'C',grey,'left',9,'I')
        l(236,12,236,107)
        t(260,90,'Action on the rational plane',ink,'left',10.8,'M')
        t(260,63,'F',teal,'left',14,'B')
        t(287,63,'Two independent directions',ink,'left',11,'R')
        t(260,36,'G',navy,'left',14,'B')
        t(287,36,'The original direction, scaled',ink,'left',11,'R')
    elif key=='gap':
        l(30,26,477,26)
        l(30,90,477,90)
        for i in range(5):
            p=30+447*i/4
            l(p,22,p,93)
            t(p,6,['0','π/4','π/2','3π/4','π'][i],grey,face='R')
        t(12,22,'0',grey)
        t(12,87,'1',grey)
        for i in range(224):
            g=lambda j:26+64*sin(2*pi*j/224)**2
            l(30+447*i/224,g(i),30+447*(i+1)/224,g(i+1),teal,1.5)
        c.setDash(5,3)
        l(30,26,477,26,navy,2)
        c.setDash()
        t(143,102,'J = 0, h = 1',teal,face='M')
        t(253,38,'J = 4, h = 0',navy,face='M')
    elif key=='local':
        t(1,95,'Prime',grey,'left',10,'M')
        t(1,60,'First curve',navy,'left',10,'M')
        t(1,25,'Second curve',teal,'left',10,'M')
        for j,p in enumerate(['5','7','11','13','17']):
            xx=130+81*j
            t(xx,95,p,ink,face='M')
            n,m=[6,9,12,9,18][j],[6,9,12,21,18][j]
            if m!=n:
                l(xx-25,18,xx+25,18,teal,1.4)
            t(xx,57,str(n),navy,size=16,face='R')
            t(xx,25,str(m),teal,size=16,face='R')
        l(0,83,494,83)
        c.setDash(3,3)
        l(333,6,333,109,grey)
        c.setDash()
    elif key=='cover':
        for i,xx in enumerate([112,368]):
            yy=61
            c.setStrokeColor(C(faint))
            c.setLineWidth(1.15)
            c.circle(xx,yy,37,stroke=1,fill=0)
            l(xx-37,yy,xx+37,yy)
            for j in range(90*(i+1)):
                a=j*pi/90
                b=a+pi/90
                l(xx+37*cos(a),yy+37*sin(a),xx+37*cos(b),yy+37*sin(b),teal if j<90 else navy,1.6)
            arrow(c,xx+4,yy+37,xx-3,yy+37)
            if i:arrow(c,xx-3,yy-37,xx+4,yy-37,navy)
            circle(c,xx+37,yy,3,navy,not i)
            circle(c,xx-37,yy,3,teal,bool(i))
            t(xx-54,yy-3,'−1',teal,face='M')
            t(xx+54,yy-3,'+1',navy,face='M')
            t(xx,4,['One turn','Two turns'][i],ink,face='M')
        l(245,9,245,108)
    elif key=='sphere':
        t(48,64,'Input word',navy,face='M')
        t(48,46,'w',teal,size=14,face='I')
        arrow(c,86,57,114,57)
        t(174,64,'Triangulated',navy,face='M')
        t(174,46,'homology 4-sphere',navy)
        for yy,label,result in [(87,'w = 1','Standard PL four-sphere'),(28,'w ≠ 1','Nontrivial fundamental group')]:
            arrow(c,235,57,285,yy)
            t(383,yy+3,label,teal,size=11.4,face='M')
            t(383,yy-14,result,navy)
    elif key=='history':
        t(24,98,'Start at 115',navy,'left',11.2,'M')
        circle(c,243,101,4,teal)
        t(254,97,'Reversal',navy,'left')
        circle(c,345,101,4,grey,True)
        t(356,97,'No reversal',navy,'left')
        l(29,62,469,62,grey)
        for n in range(124,133):
            xx=29+55*(n-124)
            yes=n in (127,128,129,131)
            circle(c,xx,62,6,teal if yes else grey,not yes)
            t(xx,35,str(n),navy,face='M')
            if n in (127,131):t(xx,17,'prime',teal,size=9.7)
    else: raise KeyError(key)
    c.restoreState()
