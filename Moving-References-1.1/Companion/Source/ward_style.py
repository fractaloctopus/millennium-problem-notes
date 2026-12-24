"""James Ward · research document standard 01. Units are PDF points.
Use frame() on a 612 by 864 canvas. The body runs from x=55 to 557, y=73 to 802.
Dates, edition identifiers, status, record and pagination belong to the source.
"""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.utils import ImageReader
import os
BASE=Path(__file__).resolve().parent
EMBLEM=ImageReader(str(BASE/'FractalOctopus.png'))
NAVY='#102541'; TEAL='#00534F'; MUTED='#334552'; RUST='#953F25'
PROFILES=[(306,'ORCID','https://orcid.org/0009-0005-2476-7489'),(353,'GitHub','https://github.com/fractaloctopus'),(401,'LinkedIn','https://www.linkedin.com/in/james-ward-3869252b0/'),(457,'X  @1fractaloctopus','https://x.com/1fractaloctopus')]
RELATED=[('Edition 03','25586264'),('Guide 1.2','25586265'),('Published 1.0','25586277')]
def register():
    p=Path(os.environ.get('WARD_FONTS',Path(os.environ.get('WINDIR','.'))/'Fonts'))
    for id,f in [('WardS','segoeui.ttf'),('WardM','seguisb.ttf'),('WardB','constanb.ttf'),('WardR','constan.ttf')]:
        if id not in pm.getRegisteredFontNames():pm.registerFont(TTFont(id,str(p/f)))
def mark(c,x,y,s,sz=8.55,f='WardM',color=MUTED,tracking=0,right=False,limit=502,url=None):
    width=lambda:pm.stringWidth(s,f,sz)+tracking*(len(s)-1)
    if width()>limit: sz*= (limit-tracking*(len(s)-1))/pm.stringWidth(s,f,sz)
    assert sz>=6.8,(s,sz)
    w=width()
    if right:x-=w
    line=c.beginText(x,y);line.setFont(f,sz);line.setFillColor(HexColor(color))
    line.setCharSpace(tracking);line.textOut(s);line.setCharSpace(0);c.drawText(line)
    if url:c.linkURL(url,(x,y-1.9,x+w,y+sz+1),relative=0,thickness=0)
def rule(c,y,col,width):
    c.setStrokeColor(HexColor(col));c.setLineWidth(width);c.line(55,y,557,y)
def frame(c,series,date,revision,status,page,total,record='',relation='Source DOI',related=RELATED,contact=False,bottom=''):
    register()
    c.saveState()
    w,h=EMBLEM.getSize()
    c.drawImage(EMBLEM,54.25,816.5,38*w/h,38)
    mark(c,95,831,'JAMES WARD',11.5,color=NAVY,tracking=1.55)
    mark(c,200,832,'/     '+series.upper(),8.7,color=TEAL,tracking=.65,limit=243)
    mark(c,557,832,date.upper(),8.5,tracking=.5,right=True,limit=108)
    rule(c,811,NAVY,1.15);rule(c,808,'#467C79',.4);rule(c,61,'#A5B5BC',.7)
    mark(c,55,46,'Factor ForWard architecture   /   WardXI engine',color=NAVY,limit=239)
    for x,tag,href in PROFILES:mark(c,x,46,tag,8.4,color=TEAL,url=href)
    mark(c,55,28,revision,8.35,tracking=.52,limit=126)
    for x,(s,rec) in zip((190,295,398),related):
        mark(c,x,28,s,8.35,color=TEAL,limit=93,url='https://doi.org/10.5281/zenodo.'+rec)
    mark(c,557,28,'%02d    /    %02d'%(page,total),8.9,color=NAVY,right=True,tracking=.55)
    mark(c,55,12,status,8.1,'WardS',MUTED,limit=248)
    if record:
        uri='10.5281/zenodo.'+str(record)
        mark(c,557,12,relation+'    '+uri,8.05,'WardS',MUTED,right=True,limit=247,url='https://doi.org/'+uri)
    elif bottom: mark(c,557,12,bottom,8.05,'WardS',MUTED,right=True,limit=247)
    elif contact:mark(c,557,12,'James Ward   /   Project contact',8.05,'WardS',MUTED,right=True)
    c.restoreState()

