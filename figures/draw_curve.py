"""Vector plot of the exact coefficient in the note. Requires reportlab."""
from math import sqrt
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

out = Path(__file__).with_name("coefficient-plot.pdf")
c = Canvas(str(out), pagesize=(560,205), invariant=1)
c.setTitle("Sign of a mixed spectral-gap coefficient")
navy, teal, orange, grey = map(HexColor,["#183B52","#07796F","#B65324","#5C6B72"])
left,right,bottom,top=38,545,36,178
X=lambda t:left+(right-left)*t/6
Y=lambda q:bottom+(top-bottom)*(q+4)/16
val=lambda t:800/3*t**4*(t*t-2)/(t*t+2)**4
c.setFillColor(HexColor("#E6F5F1"));c.rect(X(sqrt(2)),bottom,right-X(sqrt(2)),top-bottom,fill=1,stroke=0)
for y in (0,5,10):
    c.setStrokeColor(HexColor("#BCCBCD")); c.setLineWidth(.5)
    c.line(left,Y(y),right,Y(y))
    c.setFont("Helvetica",9); c.setFillColor(grey); c.drawRightString(left-5,Y(y)-3,str(y))
for t in range(7):
    c.setFillColor(grey); c.drawCentredString(X(t),bottom-13,str(t))
c.setDash(2,3);c.setStrokeColor(teal);c.line(X(sqrt(2)),bottom,X(sqrt(2)),top);c.setDash()
for a,b,col in [(0,sqrt(2),orange),(sqrt(2),6,teal)]:
    p=c.beginPath();p.moveTo(X(a),Y(val(a)))
    for i in range(1,181):
        t=a+(b-a)*i/180;p.lineTo(X(t),Y(val(t)))
    c.setStrokeColor(col);c.setLineWidth(2.4);c.drawPath(p)
c.setFillColor(navy);c.setFont("Helvetica-Bold",10);c.drawString(left,190,"MIXED COEFFICIENT  c(t)")
c.setFillColor(teal);c.setFont("Helvetica",10);c.drawString(X(sqrt(2))+8,top-13,"All 26 cyclic word classes certified")
c.setFillColor(grey);c.drawRightString(right,5,"Reflection parameter t")
c.setFillColor(teal);c.circle(X(sqrt(2)),Y(0),3,fill=1,stroke=0)
c.showPage();c.save()
