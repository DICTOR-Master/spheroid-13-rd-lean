#!/usr/bin/env python3
"""Write Challenge.lean and Solution.lean from the Lean sources of this repository (Grp5/).

Every definition and every theorem statement is copied from the source file named in the comment before its group,
character for character. The source namespaces Grp5, Grp5.Spheroid13b and Grp5.Voronoi014 all become Spheroid13RD.
Challenge.lean proves nothing (each listed theorem is `sorry`; the one helper lemma `vec3_ext`, used inside the
definition `mv`, is copied with its proof); Solution.lean is the same text with each proof taken from the sources.
Run from the repository root: python3 scripts/mk_challenge.py
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STOPS = ("/--", "/-!", "lemma ", "theorem ", "def ", "noncomputable ", "abbrev ", "instance ", "set_option ",
         "end ", "namespace ", "open ", "section", "@[", "variable ")


def block(fname, name):
    """The docstring and text of the declaration `name` in fname: up to the next blank line or declaration."""
    lines = (ROOT / fname).read_text(encoding="utf-8").split("\n")
    pat = re.compile(r"^(noncomputable )?(def|abbrev|theorem|lemma) " + re.escape(name) + r"[ :{(]")
    for i, line in enumerate(lines):
        if pat.match(line):
            start = i
            if lines[i - 1].rstrip().endswith("-/"):
                j = i - 1
                while not lines[j].startswith("/-"):
                    j -= 1
                if lines[j].startswith("/--"):
                    start = j
            end = i + 1
            while end < len(lines) and lines[end].strip() != "" and not lines[end].startswith(STOPS):
                end += 1
            return lines[start:end]
    raise SystemExit(f"{name} not found in {fname}")


def statement(fname, name):
    """Docstring and statement of theorem `name` (up to `:=`), without its proof."""
    text = "\n".join(block(fname, name))
    m = re.search(r" :=( by|$)", text, flags=re.M)  # the first `:=` that starts the proof (not a `let`)
    if not m:
        raise SystemExit(f"no := in {name}")
    return text[:m.start()]


HNF, LAT, S13, S13B, VOR = ("Grp5/HNF.lean", "Grp5/Lattice.lean", "Grp5/Spheroid13.lean", "Grp5/Spheroid13b.lean",
                            "Grp5/Voronoi014.lean")
SPC = "Grp5/Spheroid13c.lean"
LIB = {S13: "Grp5", S13B: "Grp5.Spheroid13b", VOR: "Grp5.Voronoi014", SPC: "Grp5.Spheroid13c"}

THMS = [(n, S13) for n in ["S13_cube", "index13_count", "good13_count", "block13_tiles", "good13_count_cube", "singer",
                           "paper_basis_cube", "paper_gram", "paper_covolume"]]
THMS += [(n, S13B) for n in ["L13_good", "good_iff", "rot_transitive", "stab", "basis_span", "shortest'", "short10'",
                             "short12'", "short14'"]]
THMS += [(n, VOR) for n in ["mem_blk_iff", "RV_short", "RV_lengths", "vor_eq", "facets_eq", "facets_card"]]
THMS += [(n, SPC) for n in ["inner_faces", "outer_faces", "outer_by_length", "outer_blocks", "centres_apart", "rd_faces",
                            "outer_connected"]]

HEADER = '''/-!
# DICTO Spheroid-13 RD: the block of thirteen fills space by translation, and its lattice's Voronoi cell has 14 faces

**Informal statement.** Integer vectors are `V = Fin 3 → ℤ`. The FCC lattice is written in lattice coordinates as
`ℤ³`; `fccMap` (the matrix `Bfcc`, basis `(1,1,0), (1,0,1), (0,1,1)`) carries it onto the cube-coordinate FCC lattice
`fcc`, the integer points with even coordinate sum, where neighbours are `√2` apart. `S13` is the block: a lattice point
and its twelve neighbours. `DistinctMod P H`: the points of `P` are pairwise distinct modulo `H`. `signed48` are the 48
symmetries of the cube (signed permutation matrices), `rot24` its 24 turns, `toLat g` the symmetry `g` in lattice
coordinates and `mv M` the action of an integer matrix. `L13 = {x : x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)}` is the paper's block
lattice (Kovačević's form), `blk` the same lattice in cube coordinates. `vor` is its Voronoi cell, the points of space
`x` with `|x|² ≤ |x − y|²` for every `y ∈ blk` (`sqr`, `sqd`); `RV` are 14 lattice vectors and `vorP` the solid of the
14 planes `2 x · v ≤ |v|²` (`rdz`, `nsq`). `facetVec` are the facet vectors of the cell: nonzero `v ∈ blk` with a point
of the cell on the plane of `v` that lies strictly inside the planes of all other nonzero lattice vectors.

1. `S13_cube`: the block in cube coordinates is the centre and the twelve `(±1, ±1, 0)` and permutations.
2. `index13_count`: there are 183 sublattices of index 13; `good13_count`: **exactly 8 of them have the thirteen block
   points as distinct residues**; `block13_tiles`: for each of the 8 every lattice point is a block point plus a lattice
   translation in exactly one way (**the block fills space by translation**); `good13_count_cube`: the same count in
   cube coordinates (sublattices of `fcc` of index 26 in `ℤ³`).
3. `good_iff`: **the 8 are exactly the images of `L13` under the 24 turns of the cube** (one arrangement, no handed
   forms); `rot_transitive`: the turns carry any of the 8 to any other; `L13_good`: `L13` is one of them; `singer`:
   `{0, 1, 3, 9}` is a perfect difference set modulo 13.
4. `stab`: the cube symmetries keeping `L13` are exactly the six `stab6` (three turns about the three-fold axis and
   their products with the inversion): the point group has order 6.
5. `paper_basis_cube`, `basis_span`, `paper_gram`, `paper_covolume`: the basis `(−3, 0, 1), (0, −1, 3), (1, −3, 0)`
   (cube coordinates) spans `L13`, with Gram matrix `[[10, 3, −3], [3, 10, 3], [−3, 3, 10]]` and covolume 26.
6. `shortest'`, `short10'`, `short12'`, `short14'`: its shortest vectors are 6 of squared length 10, then 2 of 12
   (`±(2, 2, 2)`, on the three-fold axis) and 6 of 14.
7. `mem_blk_iff`: `blk` is the integer points with even coordinate sum and `y₁ + 9y₂ + 3y₃ ≡ 0 (mod 13)`; `RV_short`,
   `RV_lengths`: `RV` are those 6 + 2 + 6 shortest vectors in cube coordinates; `vor_eq`: **the Voronoi cell is the
   solid of their 14 planes**; `facets_eq`, `facets_card`: **its facet vectors are exactly these 14, so the block
   lattice's Voronoi cell has exactly 14 faces**.
8. How the blocks meet (cells share a face when they differ by one of the twelve `nb`; the block is `B0 = 0 :: nb`; the
   faces are those of the rhombic dodecahedra, which every reshaped piece keeps): `inner_faces`: 36 faces are shared
   inside a block (72 ordered pairs `innerPairs`), the centre's 12 among them, so 24 among the twelve; `outer_faces`: the
   other 84 (`outerPairs`) each lie against a cell of exactly one other block (`across`), never its centre, and belong to
   outer pieces; `outer_by_length`: 54 of them against blocks at `√10` (`trans`), 12 at `√12`, 18 at `√14`;
   `outer_blocks`: the blocks met are exactly the 14 translates `RV k`, the Voronoi cell's neighbours; `centres_apart`:
   no two block centres share a face.
9. `rd_faces`: in the rhombic dodecahedron `{x | x · d ≤ 1, d ∈ nb}` (corners `rdC`, doubled) two faces sharing two
   corners (an edge) have normals at 60° (`d · e = 1`), so every dihedral angle of the centre is 120°.
10. `outer_connected`: the outer cells of all blocks (`Outer`: cells that are not block centres) form one connected
   network, each sharing a face with the next (`R`).

Not stated here: the reshaped block (corner displacements, outer surface, roundness, thicknesses, piece shapes and their
dihedral ranges, nets, the free-centre variant), which the paper finds by numerical optimisation; the Voronoi cell's
surface and roundness (Mathlib has no surface area of polyhedra); the claim that the Voronoi cell is the roundest tile
with these translations (no proof is known); the coding-theory and projective-plane background beyond the difference
set.

**Sources.** DICTO, *DICTO Spheroid-13 RD* (paper #25), Zenodo, version 3, doi:10.5281/zenodo.23483477 (concept
doi:10.5281/zenodo.23332821): Abstract, Sections 1 to 5. The question, the block's rounded quality and the name DICTO
Spheroid-13 RD are DICTO's; the block tiling is known as the radius-one perfect code of the lattice A₃ (Kovačević and
Tan 2018; Kovačević 2026, the form `x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)`), its weights are Singer's perfect difference set
(Singer 1938), as the paper states. Every definition and statement is copied from the Lean sources by
`scripts/mk_challenge.py` (namespaces renamed); the comment before each group names its file. The Lean code was written
with Claude (Anthropic).
-/'''


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out += ["public import Grp5.Voronoi014", "public import Grp5.Spheroid13c"]
    out += ["", "@[expose] public section", "", HEADER, "", "namespace Spheroid13RD", ""]
    out += ["-- from HNF.lean", ""]
    for nm in ["V", "vec3_ext", "DistinctMod"]:
        out += block(HNF, nm) + [""]
    out += ["-- from Lattice.lean", ""]
    for nm in ["Mat", "mv", "mmul", "det3", "Bfcc", "Bfcc2inv", "fccMap", "fcc", "spMat", "perms3", "signed48",
               "rot24", "toLat"]:
        out += block(LAT, nm) + [""]
    out += ["-- from Spheroid13.lean", ""]
    for nm in ["S13", "stab6", "u1", "u2", "u3", "dot", "normSq", "short14"]:
        out += block(S13, nm) + [""]
    out += ["-- from Spheroid13b.lean", ""]
    out += block(S13B, "L13") + [""]
    out += ["-- from Voronoi014.lean", ""]
    for nm in ["blk", "inBlkB", "rdz", "sqr", "sqd", "nsq", "vor", "RV", "vorP", "facetVec"]:
        out += block(VOR, nm) + [""]
    out += ["-- from Spheroid13c.lean", ""]
    for nm in ["nb", "B0", "innerPairs", "outerPairs", "across", "trans", "rdC", "Outer", "R"]:
        out += block(SPC, nm) + [""]
    for nm, fname in THMS:
        out.append(f"-- from {fname.split('/')[-1]}")
        out.append(statement(fname, nm) + " := by")
        out.append(f"  apply {LIB[fname]}.{nm} <;> assumption" if solution else "  sorry")
        out.append("")
    out += ["end Spheroid13RD", ""]
    return "\n".join(out)


if __name__ == "__main__":
    (ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
    (ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
