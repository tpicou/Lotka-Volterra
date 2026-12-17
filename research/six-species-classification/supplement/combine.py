"""Package the two Typst PDFs as one submission, using pypdf 6.21.4."""
import argparse
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from pypdf.constants import PageLabelStyle
from pypdf.generic import ArrayObject, NameObject


def combine(output):
    folder = Path(__file__).resolve().parent
    sources = [folder.parent / "paper.pdf", folder / "supplement.pdf"]
    if output.resolve() in sources:
        raise ValueError("Choose a separate output file for the combined paper.")
    paper, supplement = (PdfReader(path, strict=True) for path in sources)
    writer = PdfWriter()
    writer.append(paper, outline_item="Classification paper")
    writer.append(supplement, outline_item="Technical supplement")
    writer.add_metadata({
        "/Title": paper.metadata.title,
        "/Author": paper.metadata.author,
        "/Subject": "Six-species classification and technical supplement",
        "/Creator": "Typst",
    })
    start = len(paper.pages)
    writer.set_page_label(0, start - 1, style=PageLabelStyle.DECIMAL)
    writer.set_page_label(start, len(writer.pages) - 1, style=PageLabelStyle.DECIMAL, prefix="S-")
    for page in writer.pages[:start]:
        for ref in page.get("/Annots", []):
            annotation = ref.get_object()
            action = annotation.get("/A")
            if not action:
                continue
            uri, _, fragment = str(action.get("/URI", "")).partition("#")
            if not uri.endswith("/supplement/supplement.pdf"):
                continue
            offset = 0
            if fragment:
                target = supplement.named_destinations[fragment.removeprefix("nameddest=")]
                offset = supplement.get_destination_page_number(target)
                if not 0 <= offset < len(supplement.pages):
                    raise ValueError(f"Invalid supplement destination: {fragment}")
            del annotation["/A"]
            annotation[NameObject("/Dest")] = ArrayObject([
                writer.pages[start + offset].indirect_reference, NameObject("/Fit")
            ])
    writer.write(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    combine(parser.parse_args().output)
