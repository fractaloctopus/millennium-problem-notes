"""Typeset the private edition with ReportLab and Windows fonts."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.enums import TA_CENTER
from pypdf import PdfReader,PdfWriter
from xml.sax.saxutils import escape
from plates import *
import re,os,sys
here=Path(__file__).resolve().parent
dest=here.parent/'Papers'
dest.mkdir(exist_ok=True)
fontdir=Path(os.environ.get('WINDIR','C:/Windows'))/'Fonts'
for f,n in [('R','constan.ttf'),('I','constani.ttf'),('B','constanb.ttf'),('S','segoeui.ttf'),('M','seguisb.ttf'),('X','cambria.ttc')]:
    pm.registerFont(TTFont(f,str(fontdir/n),subfontIndex=int(f=='X')))
def width(s,f,sz):return pm.stringWidth(s,f,sz)
def para(raw,f,sz,lead,col,center=False):
    def clean(block):
        chars=pm.getFont(f).face.charToGlyph
        a=[]
        for v in block:
            if ord(v) not in chars:
                assert ord(v) in pm.getFont('X').face.charToGlyph,v
                v='<font name="X">'+escape(v)+'</font>'
            else:v=escape(v)
            a.append(v)
        return ''.join(a)
    out=[]
    off=0
    for m in re.finditer(r'([_^])(?:\{([^{}]+)\}|(\w|[∞θψℓ₀₁₂₊₋]))',raw):
        out.append(clean(raw[off:m.start()]))
        tag='sup' if m[1]=='^' else 'sub'
        rise=sz*(.22 if tag=='sub' else .38)
        out.append(f'<{tag} rise="{rise}" size="{sz*.73}">'+clean(m[2] or m[3])+'</'+tag+'>')
        off=m.end()
    out.append(clean(raw[off:]))
    val=''.join(out)
    if val.startswith('Abstract. '):
        val='<font name="B" color="'+teal+'">Abstract. </font>'+val[10:]
    return Paragraph(val,ParagraphStyle('main',fontName=f,fontSize=sz,leading=lead,textColor=C(col),alignment=TA_CENTER if center else 0,splitLongWords=0,spaceAfter=0))
def mast(c,k,j,count,name,topic):
    c.setFillColor(C(paper))
    c.rect(0,0,612,864,fill=1,stroke=0)
    device(c,63,834)
    text(c,82,830,'JAMES WARD',10,'M',navy,spacing=1.55)
    text(c,189,830,'/     MATHEMATICAL NOTES     '+k,8.7,'M',teal,spacing=.65)
    text(c,557,830,'16 DECEMBER 2026',8.5,'M',grey,'right',.65)
    rule(c,55,820,557,820,navy,1.15)
    rule(c,55,817,557,817,accent,.4)
    rule(c,55,42,557,42,faint,.7)
    text(c,55,24,'REVIEW DRAFT   /   02',8.15,'M',grey,spacing=.75)
    text(c,306,24,name,9.45,'I',grey,'center')
    text(c,557,24,'%02d    /    %02d'%(j,count),8.9,'M',navy,'right',.55)
def layout(c,lines,j,s,topic,k):
    y=802
    w=502
    x=55
    def space(d):
        nonlocal y
        y-=d*s
    def block(raw,f='R',sz=12.05,lead=16.6,col=ink,center=False,left=0,url=None):
        nonlocal y
        p=para(raw,f,sz*s,lead*s,col,center)
        _,ht=p.wrap(w-left,1200)
        if c:
            if center and len(p.blPara.lines)>1:print('split equation',k,j,raw[:40])
            p.drawOn(c,x+left,y-ht)
            if url:c.linkURL(url,(x+left,y-ht,557,y),relative=0,thickness=0)
        y-=ht
    seq=iter(lines)
    last=''
    for r in seq:
        r=r.strip()
        if not r or r.startswith('## '):continue
        if r.startswith('# '):
            if j==1:
                small=topic.upper()
                if c:text(c,x,y-10,small,9.55,'M',teal,spacing=1.0)
                space(19)
            title=r[2:]
            sz=min((31.4 if j==1 else 27.7)*s,500/width(title,'R',1))
            if c:text(c,x,y-sz,title,sz,'R',ink)
            y-=sz
            space(14)
        elif r.startswith('### '):
            n,t=r[4:].split(' | ')
            space(5 if last!='#' else 0)
            if c:
                text(c,x,y-15*s,n,10.5*s,'M',teal)
                assert width(t,'R',18.4*s)<w-23,t
                text(c,x+22,y-15*s,t,18.4*s,'R',navy)
            space(25)
        elif r.startswith('! '):
            a,b=r[2:].split(' | ')
            space(3)
            y0=y
            block(a,'B',12.7,16.7,teal,left=14)
            space(3)
            block(b,'I',12.5,16.9,ink,left=14)
            if c:rule(c,x,y0-1,x,y+2,teal,1.5)
            space(10)
        elif r.startswith('= '):
            if last!='=':space(1)
            block(r[2:],'X',13.7,19.2,navy,True)
            space(6.1)
        elif r.startswith('| '):
            tab=[r]
            for t in seq:
                if t.startswith('| '):tab.append(t)
                else:
                    assert t==''
                    break
            rows=[a[2:].split(' | ') for a in tab]
            cols=len(rows[0])
            fs=10.45*s
            def face(i):return 'M' if i==0 else 'S'
            maxs=[max(width(r[j],face(i),fs) for i,r in enumerate(rows)) for j in range(cols)]
            gap=(w-sum(maxs)-10)/(cols-1)
            assert gap>6,(k,j,gap)
            if c:rule(c,x,y,x+w,y,navy,1)
            for i,row in enumerate(rows):
                assert len(row)==cols
                space(15.1)
                xx=x+4
                for l,a in enumerate(row):
                    if c:text(c,xx+(maxs[l] if l else 0),y,a,fs,face(i),navy if not i else ink,'right' if l else 'left')
                    xx+=maxs[l]+gap
                space(6.5)
                if c:rule(c,x,y,x+w,y,teal if i==0 else faint,.65 if i==0 else .55)
            space(7.3)
        elif r.startswith('@ '):
            h=116*s
            if c:plate(c,r[2:],x,y-h,w,h)
            y-=h
            space(6)
        elif r.startswith(': '):
            block(r[2:],'S',9.6,13.0,grey)
            space(10)
        elif r.startswith('~ '):
            if last!='~':
                space(3)
                if c:rule(c,x,y,x+60,y,teal,1.05)
                space(7)
            info,_,url=r[2:].partition(' | ')
            block(info,'S',9.55,12.5,navy if url else grey,url=url)
            space(3.15)
        else:
            block(r,sz=12.45 if r.startswith('Abstract.') else 12.05,lead=17.0 if r.startswith('Abstract.') else 16.6)
            space(8.7)
        last=r[0]
    return y
def generate(p):
    k=p.name[:2]
    pages=p.read_text(encoding='utf8').strip().split('\n---\n')
    title,topic=pages[0].splitlines()[:2]
    title=title[2:]
    topic=topic[3:]
    path=dest/(p.stem+'.pdf')
    c=Canvas(str(path),pagesize=(612,864),invariant=1,pageCompression=1)
    c.setTitle(topic+' | '+title)
    c.setAuthor('James Ward')
    c.setCreator('James Ward | Mathematical Notes')
    c.setSubject('Mathematical Notes '+k+' | Review draft | 16 December 2026')
    for j,page in enumerate(pages,1):
        lines=page.replace('\n| ','\n| ').splitlines()
        fixed=[]
        for line in lines:
            if fixed and fixed[-1].startswith('| ') and not line.startswith('| '):fixed.append('')
            fixed.append(line)
        for a in range(107,76,-1):
            s=a/100
            y=layout(None,fixed,j,s,topic,k)
            if y>=49:break
        assert y>=49,(k,j,y)
        mast(c,k,j,len(pages),title,topic)
        y=layout(c,fixed,j,s,topic,k)
        print(k,j,'size',round(s*12.05,1),'bottom',round(y))
        c.showPage()
    c.save()
    return path,topic
if __name__=='__main__':
    w=PdfWriter()
    for p in sorted(here.glob('0*.md')):
        file,title=generate(p)
        w.append(str(file),outline_item=title)
    w.add_metadata({'/Title':'Mathematical Notes | The Millennium Problems','/Author':'James Ward','/Subject':'Research drafts and an expository comparison, 16 December 2026'})
    w.write(str(here.parent/'Ward-Mathematical-Notes.pdf'))
