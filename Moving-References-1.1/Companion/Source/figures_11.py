"""Additional vector figures for the interval argument. Units in PDF points."""
from pathlib import Path
import csv
from plates import C,text,rule,circle,arrow,navy,teal,grey,accent,faint
from study_figures import heights as original,plot as original_plot
heights={**original,'compare115':143,'cutratio':202,'regions':126,'removed':92,'ranges':85}
folder=Path(__file__).resolve().parent.parent/'Studies'/'Moving'/'022'
rust='#963D27'
def plot(c,key,x,y,w,h):
    if key in original:
        original_plot(c,key,x,y,w,h)
        return
    c.saveState()
    c.translate(x,y)
    c.scale(w/502,h/heights[key])
    def tx(x,y,s,sz=10,col=navy,al='left',font='S'):
        text(c,x,y,s,sz,font,col,al)
    def ln(x,y,u,v,col=faint,wt=.55):rule(c,x,y,u,v,col,wt)
    def box(x,y,w,h,col):
        c.setFillColor(C(col))
        c.rect(x,y,w,h,fill=1,stroke=0)
    if key=='removed':
        tx(0,79,'ONE WEIGHT AT A TIME',9.5,teal,'left','M')
        tx(502,79,'Start 115     /     Zero weights shown as open circles',9.2,grey,'right')
        ln(0,72,502,72,navy)
        for i in range(16):
            pos=115+i
            xx=129+21*i
            tx(xx,57,str(pos),8.8,grey,'center')
            for n,yy in [(127,40),(130,17)]:
                if pos>n:continue
                if i:ln(xx-17,yy,xx-4,yy,faint,.8)
                circle(c,xx,yy,4.1 if n==pos else 3,teal if n==pos else grey,n!=pos)
        tx(0,36,'m = 13     /     j = 12',10.4,navy,'left','M')
        tx(0,13,'m = 16     /     j = 15',10.4,navy,'left','M')
        tx(502,36,'log 127',9.2,teal,'right','M')
        tx(502,13,'log 130',9.2,teal,'right','M')
    elif key=='ranges':
        tx(0,73,'WHICH ARGUMENT APPLIES?',9.5,teal,'left','M')
        tx(502,73,'Starting index a     /     Earlier index k = a − 1',9.2,grey,'right')
        ln(0,65,502,65,navy)
        for xx,span,method,source in [(0,'1 to 10,000','Finite scan and stops','Section 8n'),(167,'10,001 to 3,594,642','Large-start proof','Sieve supplies the bounds'),(342,'From 3,594,643','Large-start proof','Dusart supplies the bounds')]:
            if xx:ln(xx-9,7,xx-9,59)
            tx(xx,47,span,10.9,teal,'left','M')
            tx(xx,29,method,10.4,navy,'left','M')
            tx(xx,12,source,9.7,grey)
        ln(0,2,502,2,teal,.6)
    elif key=='compare115':
        with (folder/'at115.csv').open() as f:
            v=[row for row in csv.DictReader(f) if int(row['endpoint'])>=123]
        assert len(v)==9
        tx(0,127,'START  115',9.3,teal,'left','M')
        tx(105,127,'Endpoint',9.6,grey)
        circle(c,324,130,3.8,teal)
        tx(334,127,'Both signs pass',9.5)
        circle(c,430,130,3.8,grey,True)
        tx(440,127,'Fails',9.5)
        ln(0,117,502,117,navy,.85)
        xx=lambda i:131+43.7*i
        box(xx(7)-16,22,32,92,'#FCEEE7')
        for Y,nm,col in [(76,'Actual primes',navy),(39,'One proposal',teal)]:
            ln(xx(0),Y,xx(8),Y,faint,.7)
            tx(0,Y-4,nm,11,col,'left','M')
        for i,row in enumerate(v):
            X=xx(i)
            tx(X,99,row['endpoint'],10.6,rust if i==7 else navy,'center','M')
            for yy,f in [(76,'observed_pass'),(39,'proposed_pass')]:
                passed=int(row[f])
                circle(c,X,yy,5,teal if passed else rust if i==7 else grey,not passed)
        tx(0,5,'First real prime at 127',9.7,grey,'left','M')
        tx(502,5,'At 130, only the second experiment passes.',9.7,rust,'right','M')
    elif key=='cutratio':
        with (folder/'numerical'/'prefix.csv').open() as f, (folder/'study.csv').open() as g:
            v=[]
            for p,q in zip(csv.DictReader(f),csv.DictReader(g),strict=True):
                assert p['start']==q['start']
                if int(q['last_length']):v.append((int(p['start']),int(q['last_length'])/int(p['checked_through'])))
        assert len(v)==9984 and max(v,key=lambda r:r[1])[0]==9950
        X=lambda a:40+444*a/10000
        Y=lambda t:30+t*.855
        tx(0,189,'LAST PASSING LENGTH  /  DIRECT SCAN LENGTH',9.15,teal,'left','M')
        tx(502,189,'9,984 starts',9.6,grey,'right','M')
        for j in [0,40,80,120,160]:
            ln(40,Y(j),484,Y(j),'#C9D7D8' if j else grey,.5)
            tx(32,Y(j)-3,str(j),9.1,grey,'right')
        for j in range(0,10001,2000):
            ln(X(j),30,X(j),26,grey)
            tx(X(j),14,f'{j:,}',9.15,grey,'center')
        tx(260,0,'Starting integer a',9.4,navy,'center','M')
        c.setFillColor(C('#197975'));c.setFillAlpha(.62)
        for a,r in v:c.rect(X(a)-.49,Y(r)-.49,.98,.98,stroke=0,fill=1)
        c.setFillAlpha(1)
        a,r=max(v,key=lambda r:r[1])
        circle(c,X(a),Y(r),3.3,rust)
        ln(355,176,463,176,rust,.72);ln(463,176,X(a)-4,Y(r)+1,rust,.72)
        tx(349,172,'161.04 at a = 9,950',10.3,rust,'right','M')
    elif key=='regions':
        tx(0,113,'RETAINED SUM AFTER A PASS',9.3,teal,'left','M')
        tx(502,113,'Increasing proposed position',9.4,grey,'right')
        ln(0,103,502,103,navy,.85)
        ln(164,97,164,15,'#B7C7CA')
        ln(336,97,336,15,'#B7C7CA')
        for x0,title,condition,action,a,b in [
         (80,'Early','n ≤ 2t + 1','Cannot rise','Use the sign at','the earlier pass.'),
         (250,'Middle','2t + 1 ≤ n ≤ 2(t + L)','Strictly negative','Compare the initial','and final squares.'),
         (420,'Late','n ≥ 2(t + L)','Strictly increasing','A failure here rules','out a later pass.')]:
            tx(x0,84,title.upper(),9.3,teal,'center','M')
            tx(x0,65,condition,11.1,navy,'center','X')
            tx(x0,44,action,12.4,navy,'center','B')
            tx(x0,27,a,10.35,grey,'center')
            tx(x0,14,b,10.35,grey,'center')
        arrow(c,2,4,499,4,teal)
    else:raise ValueError(key)
    c.restoreState()

