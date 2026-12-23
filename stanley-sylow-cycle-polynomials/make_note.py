"""Run after tectonic -o scratch/tmp/pdfs proof.tex from this directory."""
from io import BytesIO
from pathlib import Path
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

reader = PdfReader("scratch/tmp/pdfs/proof.pdf")
assert len(reader.pages) == 3, len(reader.pages)
writer = PdfWriter()
writer.add_metadata({"/Title": "The irreducible factors of Stanley's Sylow cycle polynomials for odd primes"})
for page_no, page in enumerate(reader.pages, start=1):
    layer = BytesIO()
    c = canvas.Canvas(layer, pagesize=(612,792))
    c.setFillColor(HexColor("#006960"))
    c.setFont("Helvetica-Bold",9)
    c.drawString(72,751,"ALGEBRAIC COMBINATORICS")
    c.setFillColor(HexColor("#405B6A"))
    c.setFont("Helvetica",9)
    c.drawRightString(540,751,"RESEARCH NOTE     /     15 DECEMBER 2026")
    c.setStrokeColor(HexColor("#BACDCB"))
    c.setLineWidth(0.65)
    for y in (741, 54):
        c.line(72,y,540,y)
    c.drawString(72,37,"Stanley   /   Additional Exercises   /   Chapter 7, Exercise 4(g)")
    c.setFont("Helvetica-Bold",9)
    c.drawRightString(540,37,f"{page_no}   /   3")
    c.save()
    layer.seek(0)
    page.merge_page(PdfReader(layer).pages[0])
    writer.add_page(page)
path = Path("output/pdf/Stanley-proof.pdf")
path.parent.mkdir(exist_ok=True, parents=True)
writer.write(path)
check = PdfReader(path)
for page in check.pages:
    print(len(page.extract_text()),"characters")
    for a in page.get("/Annots", []):
        print(a.get_object().get("/A"))

