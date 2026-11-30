"""Cross-check the two determinant implementations and cyclic controls for the anchored search."""
import argparse
import hashlib
import subprocess
from pathlib import Path

from anchored_graph import canonical_masks, certifies_masks
from classify import FAST_OBSTRUCTIONS, MOTIFS, NEW_OBSTRUCTIONS, SIX
from invasion_query import polynomials, setup


def entries_for_order(pattern, order):
    entries, _ = setup(pattern, True)
    n = len(entries)
    arcs = [(i,j) for i in range(n) for j in range(n) if i != j and entries[i][j][0]]

    def key(edge):
        i,j = edge
        return (i*n+j, j*n+i, -(i*n+j), -(j*n+i),
                (1 << n)*int(entries[i][j][0]>0) + i*n+j,
                (1 << n)*int(entries[i][j][0]<0) + i*n+j, i*n+j)[order]

    components = list(range(n))
    tree = set()
    if order != 6:
        for i,j in sorted(arcs, key=key):
            a,b = components[i], components[j]
            if a != b:
                tree.add((i,j))
                components = [a if c == b else c for c in components]
    count = 0
    for i,j in arcs:
        fixed = (i,j) in tree
        entries[i][j] = (entries[i][j][0], 0 if fixed else 1 << count)
        count += not fixed
    return entries


def fingerprint(pattern, order):
    entries = entries_for_order(pattern,order)
    text = "".join(f"{mode} {s} {i} {mask*8+k} {v}\n"
                   for mode in ("interior","intrinsic")
                   for (s,i),form in polynomials(entries,mode=="intrinsic").items()
                   for (mask,k),v in sorted(form.items()))
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scanner", help="compiled AnchorScan executable")
    args = parser.parse_args()
    serious = [*MOTIFS,SIX,*NEW_OBSTRUCTIONS.values(),*FAST_OBSTRUCTIONS.values()]
    for p in serious:
        n = len(p.split("/"))
        g,h = canonical_masks(p.split("/"))
        if certifies_masks(n,g,h):
            raise RuntimeError("An obstruction incorrectly passed the anchored graph test.")
    positives = [(0x3e6c20820,0x1e6800000),(0x3eac22820,0x28820820),
                 (0x74e420420,0x708000420),(0x14c4a0810,0x104480000)]
    for g,h in positives:
        if not certifies_masks(6,g,h):
            raise RuntimeError("Missing positive reference case.")
    print("All positive and negative anchored sign controls agree.")
    if not args.scanner:
        return
    controls = serious + ["/".join("".join("-" if i==j or h>>(6*j+i)&1 else "+"
                                            if g>>(6*j+i)&1 else "0" for j in range(6))
                                  for i in range(6)) for g,h in positives]
    rows = []
    for p in controls:
        signs = p.split("/")
        g = sum(1 << (6*j+i) for i,row in enumerate(signs) for j,c in enumerate(row) if i!=j and c!="0")
        h = sum(1 << (6*j+i) for i,row in enumerate(signs) for j,c in enumerate(row) if i!=j and c=="-")
        rows.append(f"{len(signs)}\t{g:x}\t{h:x}")
    exe = str(Path(args.scanner).resolve())
    for order in range(7):
        result = subprocess.run([exe,"fingerprints",str(order)], input="\n".join(rows)+"\n",
                                text=True, capture_output=True, check=True)
        if result.stdout.splitlines() != [fingerprint(p,order) for p in controls]:
            raise RuntimeError("Face coefficient mismatch at normalization " + str(order))
    print(f"Every face coefficient agrees on {len(controls)} patterns in all seven normalizations.")


if __name__ == "__main__":
    main()
