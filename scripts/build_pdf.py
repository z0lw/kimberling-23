"""Reproduce the typeset note. No external fonts or Typst packages are loaded."""
from __future__ import annotations
import argparse
from io import BytesIO
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
import typst


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "doc" / "paper.typ"
OUTPUT = ROOT / "output" / "pdf" / "SpecialNumbers.pdf"
TITLE = "A digit criterion for recurrent subsequences of floor sequences"
HEADS = [
    "The least-code criterion", "Proof by a permanent seed",
    "The matrix criterion", "Proof of the criterion", "Finite computation",
    "Recurrent indices", "Bounded error", "Doubling subsequences",
    "The number of surviving prefixes", "Size and complexity",
    "An explicit counterexample", "Indices and the limit",
    "Least orders", "Verification and sources",
]


def furniture(width: float, height: float, n: int) -> bytes:
    buf = BytesIO()
    c = Canvas(buf, pagesize=(width, height), invariant=1, pageCompression=1)
    c.addLiteral("/Artifact <</Type /Pagination>> BDC")
    left, right = 74, width - 74
    c.setStrokeColor(HexColor("#b0bec3"))
    c.setLineWidth(0.55)
    if n > 1:
        c.setFont("Helvetica-Bold", 7.9)
        c.setFillColor(HexColor("#275664"))
        c.drawString(left, height - 38, "RECURRENT SUBSEQUENCES")
        c.setFont("Helvetica", 8.35)
        c.drawRightString(right, height - 38, HEADS[n-1])
        c.line(left, height - 46.5, right, height - 46.5)
    c.line(left, 48, right, 48)
    c.setFillColor(HexColor("#485761"))
    c.setFont("Helvetica", 8)
    c.drawString(left, 33, "Kimberling  /  Problem 23")
    c.drawRightString(right, 33, f"{n}   /   {len(HEADS)}")
    c.addLiteral("EMC")
    c.showPage()
    c.save()
    return buf.getvalue()


def make() -> bytes:
    pdf, warnings = typst.compile_with_warnings(
        str(SOURCE), root=str(SOURCE.parent), ignore_system_fonts=True,
        timestamp=1797033600, pdf_tags=True)
    if warnings:
        raise RuntimeError(str(warnings))
    body = PdfReader(BytesIO(pdf))
    if len(body.pages) != len(HEADS):
        raise ValueError(f"expected {len(HEADS)} pages, found {len(body.pages)}")
    writer = PdfWriter(clone_from=body)
    writer.pdf_header = body.pdf_header
    # False is the default for this optional entry, rejected by some older readers.
    info = writer.root_object["/MarkInfo"]
    if "/Suspects" in info and info["/Suspects"].value is False:
        del info["/Suspects"]
    for i, page in enumerate(writer.pages, start=1):
        w = float(page.mediabox.width)
        h = float(page.mediabox.height)
        frame = PdfReader(BytesIO(furniture(w, h, i))).pages[0]
        page.merge_page(frame)
        page.compress_content_streams()
    writer.add_metadata({
        "/Title": TITLE,
        "/Subject": "A solution to Clark Kimberling's Problem 23, Special Numbers",
        "/Creator": "Typst and ReportLab",
        "/Producer": "pypdf",
    })
    out = BytesIO()
    writer.write(out)
    return out.getvalue()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    pdf = make()
    if args.check:
        if OUTPUT.read_bytes() != pdf:
            raise SystemExit("the checked-in PDF differs from the rebuild")
        print("The rebuilt PDF is byte-identical.")
    else:
        OUTPUT.parent.mkdir(exist_ok=True, parents=True)
        OUTPUT.write_bytes(pdf)
        print(f"Wrote {OUTPUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
