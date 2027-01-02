"""Optional illustration of the first pair of blocks."""
from PIL import Image, ImageDraw, ImageFont
from functools import lru_cache
S=3
W,H=1360,690
im=Image.new('RGB',(S*W,S*H),'#F9F8F4')
dr=ImageDraw.Draw(im)
paper='#F9F8F4'
ink='#152C42'
blue='#305987'
red='#AD452B'
mute='#526274'
green='#006960'
@lru_cache(None)
def font(size,bold=True):
    return ImageFont.truetype("C:/Windows/Fonts/msyh"+("bd" if bold else "")+".ttc",size*S)
def p(pt):return tuple(round(x*S) for x in pt)
def line(a,b,color=ink,w=4):
    dr.line([p(a),p(b)],fill=color,width=int(w*S))
def text(x,y,t,sz=22,c=ink,b=True,anchor='mm'):
    dr.text(p((x,y)),t,font=font(sz,b),fill=c,anchor=anchor)
def box(x,y,w,h,co,rad=6):
    dr.rounded_rectangle((*p((x-w/2,y-h/2)),*p((x+w/2,y+h/2))),radius=S*rad,fill=co)
def tag(x,y,t,c=blue,sz=20):
    ww=dr.textlength(t,font=font(sz))/S+16
    box(x,y,ww,sz+12,paper)
    text(x,y-1,t,sz,c)
text(51,50,'两轮交换后，同一条边被迫取两种颜色',34,ink,True,'lm')
text(1307,52,'第 1 行  ·  颜色 x',23,green,True,'rm')
line((52,96),(1308,96),'#C9D2D5',1.5)
line((490,351),(870,351),green,6)
for side in [0,1]:
    mirror=lambda x:x if not side else W-x
    pts=[(490,351),(337,224),(155,224),(337,475),(155,475),(337,143),(66,475)]
    G=[(mirror(x),y) for x,y in pts]
    for u,v in [(0,1),(0,3),(3,4),(1,5),(4,6)]:line(G[u],G[v],blue,5)
    for u,v in [(1,2),(2,3),(2,4)]:
        x1,y1=G[u];x2,y2=G[v]
        for t in range(0,96,8):
            def step(r):return (x1+(x2-x1)*r/96,y1+(y2-y1)*r/96)
            line(step(t),step(t+5.8),red,5)
    for (x,y),letter in zip(G,'ABCDE'):
        dr.ellipse([*p((x-25,y-25)),*p((x+25,y+25))],fill=ink)
        text(x,y-1,letter,24,'white')
    for x,y,lab in [(373,171,'3'),(422,268,'2'),(425,436,'3'),(246,475,'1'),(96,449,'2')]:
        tag(mirror(x),y,lab)
    for x,y,lab in [(246,224,'缺 z' if side else '缺 y'),(245,349,'缺 x'),(155,349,'缺 x')]:
        tag(mirror(x),y,lab,red)
    text(mirror(308),546,'右侧顶点 15–19' if side else '左侧顶点 0–4',22,mute,False)
text(680,246,'中心边 (0, 15)',24,ink)
for x,st in [(585,'必为 z'),(775,'必为 y')]:
    box(x,309,122,47,'#DFEFEA',12)
    text(x,308,st,24,green)
tag(680,351,'1',green,22)
text(680,408,'矛盾',26,red)
line((52,591),(1308,591),'#C9D2D5',1.5)
line((58,636),(118,636),blue,5)
text(136,636,'实线上的数字是原行号',22,ink,False,'lm')
for i in range(3):
    line((523+22*i,636),(538+22*i,636),red,5)
text(604,636,'虚线为异表边，缺某色表示将该色换成外色 a',22,ink,False,'lm')
im.resize((W*2,H*2),Image.Resampling.LANCZOS).save("pair.png")
im.resize((W,H),Image.Resampling.LANCZOS).save("preview.png")
