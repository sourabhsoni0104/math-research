"""Typeset the proof with ReportLab. Uses the standard macOS supplemental fonts."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.pagesizes import A4
import re
for name,f in [('G','Georgia'),('GI','Georgia Italic'),('GB','Georgia Bold'),('A','Arial'),('AB','Arial Bold')]:
    fm.registerFont(TTFont(name,'/System/Library/Fonts/Supplemental/'+f+'.ttf'))
fm.registerFontFamily('G',normal='G',bold='GB',italic='GI',boldItalic='GI')
fm.registerFontFamily('A',normal='A',bold='AB',italic='A',boldItalic='AB')
W,H=A4
c=Canvas('output/pdf/periods.pdf',pagesize=A4)
c.setTitle('Least periods of A001040 and its even subsequence')
L=48
w=W-2*L
navy='#15283A'
teal='#066C65'
grey='#435769'
def line(y):
    c.setLineWidth(.6)
    c.setStrokeColor(HexColor('#96B7B5'))
    c.line(L,y,W-L,y)
def label(x,y,s,f='A',size=9,col=teal):
    c.setFillColor(HexColor(col))
    c.setFont(f,size)
    c.drawString(x,y,s)
def para(s,space=7,size=11.5,leading=17.5,font='G',col=navy,center=False):
    global y
    s=re.sub(r'([ab])\{(.*?)\}',r'<i>\1</i><sub>\2</sub>',s)
    p=Paragraph(s,ParagraphStyle('text',fontName=font,fontSize=size,leading=leading,
                  alignment=int(center),textColor=HexColor(col)))
    _,height=p.wrap(w,900)
    y-=height
    p.drawOn(c,L,y)
    y-=space
def section(s):
    global y
    y-=5
    para(s,5,11.5,15,'AB',teal)
def eq(s):
    para(s,8,12,17,'G',navy,True)
label(L,H-43,'NUMBER THEORY     /     MODULAR RECURRENCES','AB')
label(W-L-89,H-43,'15 DECEMBER 2026','AB',9,grey)
line(H-54)
y=H-70
para('Least periods of A001040 and its even subsequence',12,18.8,24,'GB')
para('Let a{0} = 0, a{1} = 1 and a{k+1} = <i>k</i> a{k} + a{k−1} for <i>k</i> ≥ 1. Write b{k} = a{2k}. We count periods from index zero and take all shifts to be positive integers.')
para('<b>Theorem.</b> For every modulus <i>N</i> ≥ 1, the least period of <i>a</i> is <i>N</i> or 2<i>N</i>. For odd <i>N</i>, the least period of <i>b</i> is exactly <i>N</i>. More generally, for every modulus, <i>t</i> is a period of <i>b</i> if and only if 2<i>t</i> is a period of <i>a</i>.')
section('1     Reflect about the modulus')
para('Work modulo <i>N</i>. Put <i>R</i><sub>i</sub> = a{N+i} and <i>L</i><sub>i</sub> = a{N−i} for 0 ≤ <i>i</i> ≤ <i>N</i>. They agree at 0 and 1 because a{N+1} = a{N−1}. Reading the recurrence forward on the right and backward on the left gives')
eq('<i>R</i><sub>i+1</sub> = <i>iR</i><sub>i</sub> + <i>R</i><sub>i−1</sub>, &nbsp;&nbsp;&nbsp;&nbsp;&nbsp; <i>L</i><sub>i+1</sub> = <i>iL</i><sub>i</sub> + <i>L</i><sub>i−1</sub> &nbsp;&nbsp;&nbsp; (1 ≤ <i>i</i> &lt; <i>N</i>).')
para('Thus a{N+i} = a{N−i} by induction. In particular a{2N} = 0 and a{2N−1} = 1, so a{2N+1} = 1. The initial pair and the coefficients repeat after 2<i>N</i> steps, proving periodicity.')
para('Conversely, any period <i>s</i> gives a{s} = 0 and a{s+1} = a{s+2} = 1. The recurrence gives 1 = (<i>s</i> + 1) · 1 + 0, so <i>N</i> divides <i>s</i>. The least period is therefore <i>N</i> or 2<i>N</i>.')
section('2     Recover a shift from the even terms')
para('Suppose <i>t</i> is a period of <i>b</i>. Set <i>x</i> = 2<i>t</i>. Then a{x} = 0, a{x+2} = 1 and a{x+4} = 10. Also a{2N−2} = 1 by the recurrence at 2<i>N</i> − 1. Using both periods, a{x−2} = a{2N−2+x} = a{2N−2} = 1.')
para('Since a{x} = 0, write <i>y</i> = a{x−1} = a{x+1}. The adjacent recurrences yield')
eq('(<i>x</i> − 1)<i>y</i> = −1, &nbsp;&nbsp;&nbsp;&nbsp;&nbsp; (<i>x</i> + 1)<i>y</i> = 1.')
para('Cross-multiplying gives 2<i>x</i> = 0. For odd <i>N</i>, this forces <i>N</i> to divide <i>t</i>, since 2<i>x</i> = 4<i>t</i>. And <i>N</i> is a period of <i>b</i> because 2<i>N</i> is a period of <i>a</i>. This proves the least-period claim.')
para('For arbitrary <i>N</i>, use 10 = a{x+4} = (<i>x</i> + 3)(<i>x</i> + 2 + <i>y</i>) + 1. The two equations above give (<i>x</i> + 3)<i>y</i> = 3, so <i>x</i><super>2</super> + 5<i>x</i> = 0. But this is (<i>t</i> + 2)(2<i>x</i>) + <i>x</i> = 0. Hence <i>x</i> = 0 and <i>y</i> = 1. The recurrence restarts at shift 2<i>t</i>. The converse follows by reading only the even terms.')
section('3     A consequence for even moduli')
para('For even <i>N</i>, Lemma 3 of Elsner and Havens gives (a{N}, a{N+1}) = (0, 1) exactly when 8 divides <i>N</i>, since their numerator <i>p</i><sub>j</sub> equals a{j+2}. Thus the least period of <i>a</i> is <i>N</i> in that case and 2<i>N</i> otherwise. By Section 2, the least period of <i>b</i> is respectively <i>N</i>/2 or <i>N</i>.')
print('body bottom',y)
line(134)
y=124
para('<b>Source.</b>  joro, <a color="#066C65" href="https://mathoverflow.net/q/487169">MathOverflow 487169</a>, Conjectures 1 and 2 (2025). Sequence <a color="#066C65" href="https://oeis.org/A001040">OEIS A001040</a>.',5,9,12,'A',grey)
para('<b>Prior work.</b>  <a color="#066C65" href="https://doi.org/10.1016/j.laa.2008.04.021">Elsner and Komatsu (2008)</a> study periods of a class including this recurrence. <a color="#066C65" href="https://christopherhavens.github.io/assets/pdf/DiophantineAnalysis.pdf#page=8">Elsner and Havens (2023), Lemma 3</a>, give congruences for even moduli. No priority claim is made for the full sequence. No prior proof of the exact odd-modulus result for the even subsequence was located. The literature search was incomplete.',5,9,12,'A',grey)
para('<b>Sections 1 and 2.</b>  Lean 4.36.0 with Mathlib   /   Lab.main_theorem and Lab.even_period_iff   /   GATE PASS',0,9,12,'A',teal)
print('footer bottom',y)
c.save()
