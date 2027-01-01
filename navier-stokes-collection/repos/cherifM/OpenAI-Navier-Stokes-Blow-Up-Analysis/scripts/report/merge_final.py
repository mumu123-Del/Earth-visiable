"""Merge cover.pdf (page 0) with report.pdf -> final report PDF, A4-normalized.

Uses PdfWriter.append() so hyperref's named destinations and outline
(bookmarks) survive the merge, keeping the TOC clickable.
"""
from pypdf import PdfReader, PdfWriter

A4_W, A4_H = 595.28, 841.89  # points

BASE = "/home/z/my-project/scripts/report"
OUT = "/home/z/my-project/download/vortex_model/Analytical_Concentrating_Vortex_Model_Report.pdf"

writer = PdfWriter()

# cover: force exact A4 (html2poster's 794px page is ~0.6pt off)
cover_reader = PdfReader(f"{BASE}/cover.pdf")
cover_page = cover_reader.pages[0]
cover_page.scale_to(A4_W, A4_H)
writer.add_page(cover_page)

# body: append() preserves named destinations -> clickable TOC + bookmarks
writer.append(f"{BASE}/report.pdf")

writer.add_metadata({
    "/Title": ("An Analytical Concentrating-Vortex Model Inspired by "
               "Finite-Time Navier-Stokes Blow-Up Constructions"),
    "/Author": "Z.ai (GLM)",
    "/Creator": "Z.ai Automated Research & Technical Report Pipeline",
    "/Subject": ("Reduced analytical vortex model and manufactured "
                 "Navier-Stokes solutions"),
    "/Keywords": ("Navier-Stokes, vortex, manufactured solutions, "
                  "Lamb-Oseen, finite-time amplification"),
})
with open(OUT, "wb") as f:
    writer.write(f)

r = PdfReader(OUT)
sizes = {(round(float(p.mediabox.width), 1), round(float(p.mediabox.height), 1))
         for p in r.pages}
print(f"merged -> {OUT}")
print(f"pages: {len(r.pages)}   sizes: {sizes}")
annots = r.pages[1].get("/Annots")
print(f"TOC page link annotations: {len(annots) if annots else 0}")
