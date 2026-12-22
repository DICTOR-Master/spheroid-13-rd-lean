# DICTO Spheroid-13 RD: the block of thirteen fills space by translation, and its lattice's Voronoi cell has 14 faces (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of the exact lattice results of **DICTO's paper *DICTO Spheroid-13 RD*** (paper #25,
Zenodo, version 3, DICTO DOI: 10.5281/zenodo.23483477; concept DOI 10.5281/zenodo.23332821): a rhombic dodecahedron
with its twelve face neighbours, thirteen cells of the face-centred cubic honeycomb, **fills space by translation
alone**: of the 183 sublattices of index 13 exactly 8 have the thirteen lattice points as a complete set of
representatives, and **the 8 are the turns of one arrangement**, the lattice `x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)`, with point
group of order 6, the stated basis, Gram matrix and covolume 26, and shortest vectors 6 + 2 + 6; and **the block
lattice's Voronoi cell has exactly 14 faces**, its neighbours the 14 shortest vectors.

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic), as declared in formalization.yaml.

## The theorems

Integer vectors are `V = Fin 3 → ℤ`. The FCC lattice is written in lattice coordinates as `ℤ³`; `fccMap` (matrix
`Bfcc`, basis `(1,1,0), (1,0,1), (0,1,1)`) carries it to cube coordinates, where it is `fcc`, the integer points with even
coordinate sum. `S13` is the block (a point and its twelve neighbours); `DistinctMod P H` says the points of `P` are
pairwise distinct modulo `H`. `signed48` are the 48 symmetries of the cube, `rot24` the 24 turns, `toLat g` a symmetry in
lattice coordinates and `mv M` the action of an integer matrix. `L13 = {x : x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)}` is the
paper's block lattice, `blk` the same lattice in cube coordinates. `vor` is its Voronoi cell, `{x ∈ ℝ³ : |x|² ≤ |x − y|²
for all y ∈ blk}`; `RV` are 14 lattice vectors and `vorP` the solid of their planes `2 x · v ≤ |v|²`; `facetVec` are the
facet vectors of the cell. The compared theorems (namespace `Spheroid13RD`):

| Lean | statement |
|---|---|
| `S13_cube` | the block in cube coordinates: the centre and the twelve `(±1, ±1, 0)` and permutations |
| `index13_count` | there are exactly 183 subgroups of `ℤ³` of index 13 |
| `good13_count` | exactly 8 of them have the thirteen block points pairwise distinct modulo the subgroup |
| `block13_tiles` | for each of these, every lattice point is a block point plus a subgroup vector in exactly one way |
| `good13_count_cube` | the same count 8 in cube coordinates, among the subgroups of `fcc` of index 26 in `ℤ³` |
| `good_iff` | the 8 are exactly the images of `L13` under the 24 turns of the cube |
| `rot_transitive` | the 24 turns carry any of the 8 to any other |
| `L13_good` | `L13` has index 13 and the thirteen points are distinct modulo it |
| `singer` | every nonzero residue mod 13 is a difference of two of `0, 1, 3, 9` in exactly one way |
| `stab` | a cube symmetry keeps `L13` if and only if it is one of the six in `stab6` |
| `paper_basis_cube`, `basis_span` | the vectors `u1, u2, u3` are `(−3,0,1), (0,−1,3), (1,−3,0)` in cube coordinates and generate `L13` |
| `paper_gram`, `paper_covolume` | their Gram matrix is `[[10,3,−3],[3,10,3],[−3,3,10]]`, the determinant `−26` |
| `shortest'` | no nonzero vector of `L13` has squared length below 10 |
| `short10'`, `short12'`, `short14'` | 6 vectors of squared length 10, 2 of 12 (`±(2,2,2)`), 6 of 14 |
| `mem_blk_iff` | `y ∈ blk` iff `y₁ + y₂ + y₃` is even and `13 ∣ y₁ + 9y₂ + 3y₃` |
| `RV_short`, `RV_lengths` | `RV` is the list `short14` (the 6 + 2 + 6 shortest vectors) in cube coordinates, with squared lengths 10 (6), 12 (2), 14 (6) |
| `vor_eq` | the Voronoi cell is the solid of the 14 planes of `RV` |
| `facets_eq` | the facet vectors of the cell are exactly the 14 `RV k` |
| `facets_card` | the Voronoi cell has exactly 14 faces |
| `inner_faces` | inside a block 36 faces are shared (72 ordered pairs `innerPairs`), the centre's 12 among them, so 24 among the twelve |
| `outer_faces` | the other 84 faces (`outerPairs`) each lie against a cell of exactly one other block (`across`), never its centre, and belong to outer pieces |
| `outer_by_length` | 54 of them lie against blocks at `√10` (`trans`), 12 at `√12`, 18 at `√14` |
| `outer_blocks` | the blocks met are exactly the 14 translates `RV k`, the Voronoi cell's neighbours |
| `centres_apart` | no block translation is a neighbour vector: the centres never meet |
| `rd_faces` | in the rhombic dodecahedron (corners `rdC`, doubled) faces sharing an edge have normals at 60°: every dihedral angle of the centre is 120° |
| `outer_connected` | the outer cells of all blocks (`Outer`) form one connected network under shared faces (`R`) |

## Correspondence with the paper

| Paper #25 | Lean (`Challenge.lean`, namespace `Spheroid13RD`) |
|---|---|
| Abstract, §1: of the 183 sublattices of index 13 exactly 8 have the thirteen points as a complete set of representatives; the block fills space by translation | `index13_count`, `good13_count`, `block13_tiles`, `good13_count_cube`, `S13_cube` |
| Abstract, §1: the 8 are turns of one arrangement, no left- and right-handed forms | `good_iff`, `rot_transitive`, `L13_good` |
| §1: basis, Gram matrix, covolume 26 | `paper_basis_cube`, `basis_span`, `paper_gram`, `paper_covolume` |
| §1: shortest vectors 6 of √10, 2 of √12 along a three-fold axis, 6 of √14 | `shortest'`, `short10'`, `short12'`, `short14'` |
| §1: point group of order 6, three turns about the axis and the inversion | `stab` |
| §1: the lattice `x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)` (Kovačević); `0, 1, 3, 9` is Singer's perfect difference set | `L13` (definition), `mem_blk_iff`, `singer` |
| Abstract, §2: the block lattice's Voronoi cell has 14 faces | `vor_eq`, `facets_eq`, `facets_card` |
| §5: 36 faces shared inside a block (12 + 24); all 84 outer faces against neighbouring blocks, 54 / 12 / 18 at √10 / √12 / √14; each block meets 14 others, the Voronoi cell's neighbours | `inner_faces`, `outer_faces`, `outer_by_length`, `outer_blocks`, `facets_eq`, `RV_short`, `RV_lengths` |
| Abstract, §§4–5: the centres never meet; the outer pieces form one connected keyed network | `centres_apart`, `outer_connected` |
| §3: the rhombic dodecahedron's dihedral angles are all 120° (stated on its 14 listed corners rdC; that these are all its corners is the classical fact, not proved here; that the reshaped centre is a scaled rhombic dodecahedron is part of the numerical construction, not formalised) | `rd_faces` |

Not formalised, with the reason: the reshaped block of §§2–7 (corner displacements, outer surface, roundness, centre size, volumes, thicknesses, piece
shapes and dihedral ranges, nets, the free-centre variant, "no rounder valid block was found"): numerical optima of a
sequential quadratic programme, given to 10⁻¹³ or as decimals, with no exact form to state; the Voronoi cell's surface
46.7464 and roundness 0.748: Mathlib has no surface area of a polyhedron (no polygon area for the 2-dimensional Hausdorff
measure), so neither can be stated faithfully; "the roundest convex tile with these translations": no proof is known (the
paper states it as a comparison); the centre as one of Fedorov's parallelohedra filling space alone (§4): a classical
fact the paper cites, and Mathlib has no tiling by Voronoi cells to state it; the coding-theory background (Kovačević and
Tan, Golomb and Welch, Etzion, Gravier, Mollard and Payan): cited results, not claims of the paper. These limits are stated in `formalization.yaml` (`status`,
`fidelity`) and in `CLAIMS.md`.

## Proof account

`Grp5/HNF.lean`: every subgroup of `ℤ³` of finite index `k` is the span of exactly one Hermite normal form with
`a d f = k`, and that span has index `a d f`; so the subgroups of index 13 are a finite list (`hnfFinset 13`, 183 forms),
and membership is decided by reduction. `Grp5/Lattice.lean`: the FCC map, the 48 cube symmetries in lattice
coordinates, and the transfer of counts to cube coordinates. `Grp5/Spheroid13.lean`: the 8 good forms by a kernel
decision over the 183, the lattice tiling from distinct residues and index 13, the turns between the 8 and the stabiliser
by row tests, the basis, Gram matrix and shortest vectors by a box bound (`normSq x ≤ 14` forces coordinates in
`[−4, 4]`). `Grp5/Spheroid13b.lean` restates these for `L13`, the congruence form (`L13_eq : L13 = h0.lat`), with no
Hermite normal forms in the statements. `Grp5/Voronoi014.lean`: the Voronoi cell. For a point of the 14-plane solid
every coordinate is at most `25/13` in size (six exact certificates, each a nonnegative combination of three of the
planes); a lattice vector with a coordinate of size at least 6 then never bounds the solid (an elementary estimate);
each of the 52 nonzero lattice vectors in the box `[−5, 5]³` has an exact certificate `d ℓ = cᵢRᵢ + cⱼRⱼ + cₖRₖ` with
`cᵢ|Rᵢ|² + cⱼ|Rⱼ|² + cₖ|Rₖ|² ≤ d|ℓ|²`, `c ≥ 0` (Farkas; found at a corner of the cell where the three planes meet),
so the 14 planes imply all others (`vor_eq`). For the faces: the midpoint `v/2` of each of the 14 lies in the cell and
strictly inside every other bisector plane (a finite check in `[−3, 3]³` plus `2v·w ≤ |v|² + |w|²` for longer `w`);
conversely a facet vector outside the 14 is impossible, because its certificate has a positive coefficient on some
`Rᵢ`, whose plane would then also be attained (`cert_tight`).

## Checks

* Full build (`lake build`) on a Linux machine; only the standard axioms `propext`, `Classical.choice`, `Quot.sound`
  (or a subset) for all 31 compared theorems (`#print axioms`).
* No `sorry`, `admit`, `native_decide` or `axiom` outside `Challenge.lean`.
* Controls: 31 altered statements, each rejected: 184 sublattices; 9 good ones (also by the finite search); another
  sublattice taken as good; a point group of order 7; every turn keeping `L13`; the good ones as images under the point
  group only; `{0, 1, 3, 8}` as a difference set; a Gram entry 4; covolume 27; shortest length 11; 7, 3 and 5 vectors of
  squared length 10, 12 and 14; the congruence with weight 8; the coordinate bound `24/13`; `(1, 1, 1)` as a lattice
  vector; each midpoint strictly inside its own plane; the cell cut by 13 of the planes; 13 and 15 faces; a facet vector
  `(4, 0, 2)`; a length 16 among the 14; the block with `(2, 0, 0)` in place of `(1, 1, 0)`; 37 inner faces, 85 outer faces, 55 against the nearest blocks, a block met at `(2, 0, 0)`, two
  centres meeting, right dihedral angles at the centre, a centre joined to the outer network.
* `scripts/verify-comparator.sh`: the local comparator accepts `Solution.lean` against `Challenge.lean` with Lean's
  kernel, NanoDa and con-ron (`CON_RON_JOBS` limits con-ron's jobs on small machines).
* `Challenge.lean` and `Solution.lean` are generated by `scripts/mk_challenge.py`; `scripts/check-lean-sources.py`
  checks the module headers and line limits.

## Credits

The question whether the rhombic dodecahedron's thirteen fills space, the block's rounded keyed quality, the true
rhombic dodecahedron at its centre and the name DICTO Spheroid-13 RD are DICTO's. The block tiling is known, as the
paper states: it is the radius-one perfect code of the lattice A₃ (Kovačević and Tan 2018), written as
`x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)` by Kovačević (2026), and its weights are Singer's perfect difference set (Singer 1938).
Mathlib and the Lean FRO toolchain.

## Building

```
lake exe cache get
lake build
scripts/verify-comparator.sh
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The entry is submitted through Palomar's form,
https://submit.palomar-registry.org/. Every module builds in under a minute with about 7 GB of memory.

## Licence

Apache-2.0 (the Lean code). The paper is CC BY-SA 4.0.
