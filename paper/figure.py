"""Draw the two true-scale meridians from the tabulated illustration data."""
import json
from math import pi, sin, hypot
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as color

HERE=Path(__file__).resolve().parent
data=json.loads((HERE.parent/"code/panels.json").read_text())
fontdir=Path(reportlab.__file__).parent/"fonts"
for label,key in (("Regular","Vera"),("Bold","VeraBd")):
    pdfmetrics.registerFont(TTFont(label,str(fontdir/(key+".ttf"))))
pdf=Canvas(str(HERE/"meridians.pdf"),pagesize=(464,158),invariant=True,initialFontName="Regular")
pdf.setTitle("Two families of current lines in Nobili's experiment")
pdf.setAuthor("Alexander J. D. Russell")
ink=color("#14344B")
light=color("#D2DEE0")
muted=color("#416371")
accent=color("#A84229")
green=color("#12675F")
paper=color("#F6FAFA")


def text(x,y,words,size=8.5,align="left",tone=ink,weight="Regular"):
    pdf.setFont(weight,size)
    pdf.setFillColor(tone)
    {"center":pdf.drawCentredString,"left":pdf.drawString,
     "right":pdf.drawRightString}[align](x,y,words)


def stroke(x,y,xe,ye,tone,width):
    pdf.setStrokeColor(tone)
    pdf.setLineWidth(width)
    pdf.line(x,y,xe,ye)


def panel(entry,x,heading):
    scale=79
    width=entry["wall"] or 3.25
    l=width*scale
    bottom=33
    top=bottom+scale
    text(x-12,143,heading,9.8,weight="Bold")
    text(x-12,128,"Electrode at half height" if entry["wall"] else "Electrode at the surface",8.4,tone=muted)
    pdf.setFillColor(paper)
    pdf.rect(x,bottom,l,scale,stroke=0,fill=1)
    for tick in (0,.5,1):
        y=bottom+scale*tick
        if tick==.5:
            pdf.setDash(2,2)
            stroke(x,y,x+l,y,light,.52)
            pdf.setDash()
        text(x-4,y-2.5,f"{tick:g}",7.8,"right",muted)
    for j in range(1,int(width)+1):
        u=x+j*scale
        stroke(u,bottom,u,top,light,.5)
        stroke(u,bottom,u,bottom-4,ink,.72)
        text(u,bottom-13,str(j),8,"center",muted)
    stroke(x,bottom,x,top,muted,.65)
    stroke(x,top,x+l,top,muted,.65)
    stroke(x,bottom,x+l,bottom,ink,1.55)
    text(x,bottom-13,"0",8,"center",muted)
    text(x+l/2,3,"Plate radius  r",8.4,"center",muted)
    if entry["wall"]:
        stroke(x+l,bottom,x+l,top,ink,1.25)
        text(x+l,bottom-13,"1.8",8,"center",muted)
    else:
        stroke(x+l-4,bottom+2.5,x+l,bottom,ink,1)
        stroke(x+l-4,bottom-2.5,x+l,bottom,ink,1)
    for s,tip,zs in zip(data["levels"],entry["exits"],entry["z"]):
        coords=[(x+scale*tip*sin(i*pi/2/data["steps"]),bottom+scale*z)
                for i,z in enumerate(zs)]
        path=pdf.beginPath()
        path.moveTo(*coords[0])
        for pt in coords[1:]:
            path.lineTo(*pt)
        special=s==1.48
        pdf.setStrokeColor(accent if special else green)
        pdf.setLineWidth(1.55 if special else .91)
        pdf.setLineJoin(1)
        pdf.drawPath(path)
        if special:
            i=57
            tx,ty=coords[i]
            dx,dy=(u-v for u,v in zip(coords[i],coords[i-1]))
            mag=hypot(dx,dy)
            dx/=mag
            dy/=mag
            p=pdf.beginPath()
            p.moveTo(tx+4*dx,ty+4*dy)
            for sign in (-1,1):
                p.lineTo(tx-3*dx+2.5*sign*dy,ty-3*dy-2.5*sign*dx)
            p.close()
            pdf.setFillColor(accent)
            pdf.drawPath(p,stroke=0,fill=1)
    pdf.setFillColor(ink)
    pdf.circle(x,bottom+scale*entry["height"],2.65,stroke=0,fill=1)


panel(data["panels"][0],17,"A   Insulating wall")
panel(data["panels"][1],201,"B   Open slab")
pdf.showPage()
pdf.save()
