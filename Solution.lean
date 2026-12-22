module

public import Mathlib
public import Grp5.Voronoi014
public import Grp5.Spheroid13c

@[expose] public section

/-!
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
-/

namespace Spheroid13RD

-- from HNF.lean

/-- Integer vectors with three coordinates. -/
abbrev V := Fin 3 → ℤ

theorem vec3_ext {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The points of `P` are pairwise distinct modulo `H`. -/
def DistinctMod (P : List V) (H : AddSubgroup V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x - y ∈ H → x = y

-- from Lattice.lean

abbrev Mat := Fin 3 → Fin 3 → ℤ

/-- An integer matrix acting on `ℤ³`. -/
def mv (M : Mat) : V →+ V where
  toFun x := ![M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2, M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2,
    M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2]
  map_zero' := by refine vec3_ext ?_ ?_ ?_ <;> simp
  map_add' x y := by refine vec3_ext ?_ ?_ ?_ <;> simp <;> ring

/-- Matrix product. -/
def mmul (A B : Mat) : Mat := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- Determinant. -/
def det3 (M : Mat) : ℤ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- Lattice coordinates to cube coordinates: basis `(1,1,0)`, `(1,0,1)`, `(0,1,1)`. -/
def Bfcc : Mat := !![1, 1, 0; 1, 0, 1; 0, 1, 1]

/-- Twice the inverse of `Bfcc`. -/
def Bfcc2inv : Mat := !![1, 1, -1; 1, -1, 1; -1, 1, 1]

def fccMap : V →+ V := mv Bfcc

/-- The FCC lattice. -/
def fcc : AddSubgroup V := fccMap.range

/-- Signed permutation matrix: row `i` has the entry `s i` in column `p i`. -/
def spMat (p0 p1 p2 : Fin 3) (s0 s1 s2 : ℤ) : Mat :=
  fun i j => if i = 0 then (if j = p0 then s0 else 0) else if i = 1 then (if j = p1 then s1 else 0)
    else (if j = p2 then s2 else 0)

def perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- The 48 symmetries of the cube (the full octahedral group) as signed permutation matrices. -/
def signed48 : List Mat :=
  perms3.flatMap fun p => [1, -1].flatMap fun s0 => [1, -1].flatMap fun s1 =>
    [1, -1].map fun s2 => spMat p.1 p.2.1 p.2.2 s0 s1 s2

/-- The 24 turns (determinant 1). -/
def rot24 : List Mat := signed48.filter fun g => det3 g = 1

/-- A cube symmetry written in lattice coordinates: `Bfcc⁻¹ g Bfcc` (exact division by 2). -/
def toLat (g : Mat) : Mat := fun i j => mmul (mmul Bfcc2inv g) Bfcc i j / 2

-- from Spheroid13.lean

/-- The block of thirteen in lattice coordinates. -/
def S13 : List V :=
  [![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
   ![1, -1, 0], ![-1, 1, 0], ![1, 0, -1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, 1]]

/-- The six symmetries keeping it: identity, the turns `(x,y,z) ↦ (y,z,x)`, `(z,x,y)`, and their
products with the inversion. -/
def stab6 : List Mat :=
  [spMat 0 1 2 1 1 1, spMat 0 1 2 (-1) (-1) (-1), spMat 1 2 0 1 1 1, spMat 1 2 0 (-1) (-1) (-1),
   spMat 2 0 1 1 1 1, spMat 2 0 1 (-1) (-1) (-1)]

def u1 : V := ![-2, -1, 2]

def u2 : V := ![-2, 2, 1]

def u3 : V := ![-1, 2, -2]

def dot (x y : V) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Squared length in cube coordinates. -/
def normSq (x : V) : ℤ := dot (fccMap x) (fccMap x)

/-- Box check: every lattice vector of squared length at most 14 is one of the 6 + 2 + 6 listed. -/
def short14 : List V :=
  [![-2, -1, 2], ![-2, 2, 1], ![-1, 2, -2], ![1, -2, 2], ![2, -2, -1], ![2, 1, -2],
   ![-1, -1, -1], ![1, 1, 1],
   ![-3, 1, 0], ![-1, 0, 3], ![0, -3, 1], ![0, 3, -1], ![1, 0, -3], ![3, -1, 0]]

-- from Spheroid13b.lean

/-- **The paper's block lattice** in lattice coordinates: `x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)`. -/
def L13 : AddSubgroup V where
  carrier := {x | (13 : ℤ) ∣ x 0 + 3 * x 1 + 9 * x 2}
  add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ =>
    ⟨a + b, show x 0 + y 0 + 3 * (x 1 + y 1) + 9 * (x 2 + y 2) = 13 * (a + b) by linear_combination ha + hb⟩
  zero_mem' := ⟨0, show (0 : ℤ) + 3 * 0 + 9 * 0 = 13 * 0 by norm_num⟩
  neg_mem' := fun {x} ⟨a, ha⟩ => ⟨-a, show -x 0 + 3 * -x 1 + 9 * -x 2 = 13 * -a by linear_combination -ha⟩

-- from Voronoi014.lean

/-- The block lattice in cube coordinates. -/
def blk : AddSubgroup V := L13.map fccMap

/-- The test for `blk`. -/
def inBlkB (y : V) : Bool := decide ((2 : ℤ) ∣ y 0 + y 1 + y 2) && decide ((13 : ℤ) ∣ y 0 + 9 * y 1 + 3 * y 2)

/-- `x · y` for a point `x` of space and an integer vector `y`. -/
noncomputable def rdz (x : Fin 3 → ℝ) (y : V) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- `|x|²`. -/
noncomputable def sqr (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- `|x − y|²`. -/
noncomputable def sqd (x : Fin 3 → ℝ) (y : V) : ℝ := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2

/-- `|y|²` for an integer vector. -/
def nsq (y : V) : ℤ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

/-- **The Voronoi cell of the block lattice**: the points at least as near to `0` as to every lattice point. -/
def vor : Set (Fin 3 → ℝ) := {x | ∀ y ∈ blk, sqr x ≤ sqd x y}

/-- The 14 shortest lattice vectors in cube coordinates (`fccMap` of `short14`). -/
def RV : Fin 14 → V := ![![-3, 0, 1], ![0, -1, 3], ![1, -3, 0], ![-1, 3, 0], ![0, 1, -3], ![3, 0, -1], ![-2, -2, -2],
  ![2, 2, 2], ![-2, -3, 1], ![-1, 2, 3], ![-3, 1, -2], ![3, -1, 2], ![1, -2, -3], ![2, 3, -1]]

/-- The solid of the 14 planes. -/
def vorP : Set (Fin 3 → ℝ) := {x | ∀ k, 2 * rdz x (RV k) ≤ (nsq (RV k) : ℝ)}

/-- The facet vectors of the cell: nonzero lattice vectors `v` with a point of the cell on the plane of `v` that lies
strictly inside the planes of all other nonzero lattice vectors. -/
def facetVec : Set V :=
  {v | v ∈ blk ∧ v ≠ 0 ∧ ∃ x ∈ vor, sqr x = sqd x v ∧ ∀ w ∈ blk, w ≠ 0 → w ≠ v → sqr x < sqd x w}

-- from Spheroid13c.lean

/-- The twelve neighbour vectors of the face-centred cubic lattice. -/
def nb : List V := [![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1], ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

/-- The block: the centre and its twelve neighbours. -/
def B0 : List V := ![0, 0, 0] :: nb

def innerPairs : List (V × V) := (B0.flatMap fun p => nb.map fun d => (p, d)).filter fun e => decide (e.1 + e.2 ∈ B0)

def outerPairs : List (V × V) := (B0.flatMap fun p => nb.map fun d => (p, d)).filter fun e => decide (e.1 + e.2 ∉ B0)

/-- The position, in its own block, of the cell `q` outside the block. -/
def across (q : V) : V := (B0.find? fun r => inBlkB (q - r)).getD 0

/-- The translation to the block of the cell across face `e`. -/
def trans (e : V × V) : V := e.1 + e.2 - across (e.1 + e.2)

/-- The 14 corners of the rhombic dodecahedron `{x | x · d ≤ 1 for d ∈ nb}`, doubled. -/
def rdC : List V := [![2, 0, 0], ![-2, 0, 0], ![0, 2, 0], ![0, -2, 0], ![0, 0, 2], ![0, 0, -2], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]

/-- An outer cell: a cell of the honeycomb that is not a block centre. -/
def Outer (y : V) : Prop := (2 : ℤ) ∣ y 0 + y 1 + y 2 ∧ ¬ (13 : ℤ) ∣ y 0 + 9 * y 1 + 3 * y 2

/-- Two outer cells sharing a face. -/
def R (y z : V) : Prop := Outer y ∧ Outer z ∧ z - y ∈ nb

-- from Spheroid13.lean
/-- In cube coordinates: the centre and the twelve vectors `(±1, ±1, 0)` and permutations. -/
theorem S13_cube : S13.map fccMap =
    [![0, 0, 0], ![1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![-1, 0, -1], ![0, 1, 1], ![0, -1, -1],
     ![0, 1, -1], ![0, -1, 1], ![1, 0, -1], ![-1, 0, 1], ![1, -1, 0], ![-1, 1, 0]] := by
  apply Grp5.S13_cube <;> assumption

-- from Spheroid13.lean
/-- There are exactly 183 sublattices of index 13. -/
theorem index13_count : {H : AddSubgroup V | H.index = 13}.ncard = 183 := by
  apply Grp5.index13_count <;> assumption

-- from Spheroid13.lean
/-- Of the 183 sublattices of index 13 exactly 8 have the thirteen points as distinct residues. -/
theorem good13_count : {H : AddSubgroup V | H.index = 13 ∧ DistinctMod S13 H}.ncard = 8 := by
  apply Grp5.good13_count <;> assumption

-- from Spheroid13.lean
/-- Each of the eight is a lattice tiling by the block: every lattice point is a block point plus a
translation, in exactly one way. -/
theorem block13_tiles (H : AddSubgroup V) (hi : H.index = 13) (hd : DistinctMod S13 H) :
    ∀ x : V, ∃! s, s ∈ S13 ∧ x - s ∈ H := by
  apply Grp5.block13_tiles <;> assumption

-- from Spheroid13.lean
/-- The same count in cube coordinates: sublattices of FCC of index 13 in FCC (26 in `ℤ³`). -/
theorem good13_count_cube :
    {L : AddSubgroup V | L ≤ fcc ∧ L.index = 2 * 13 ∧ DistinctMod (S13.map fccMap) L}.ncard = 8 := by
  apply Grp5.good13_count_cube <;> assumption

-- from Spheroid13.lean
/-- `{0, 1, 3, 9}` is a perfect difference set modulo 13 (Singer): every nonzero residue is a
difference of two of its elements in exactly one way. -/
theorem singer : ∀ r : ZMod 13, r ≠ 0 →
    (((({0, 1, 3, 9} : Finset (ZMod 13)) ×ˢ ({0, 1, 3, 9} : Finset (ZMod 13))).filter
      fun p => p.1 - p.2 = r).card = 1) := by
  apply Grp5.singer <;> assumption

-- from Spheroid13.lean
theorem paper_basis_cube : fccMap u1 = ![-3, 0, 1] ∧ fccMap u2 = ![0, -1, 3] ∧
    fccMap u3 = ![1, -3, 0] := by
  apply Grp5.paper_basis_cube <;> assumption

-- from Spheroid13.lean
/-- Gram matrix `[[10, 3, −3], [3, 10, 3], [−3, 3, 10]]` of the cube-coordinate basis. -/
theorem paper_gram :
    let w1 : V := ![-3, 0, 1]; let w2 : V := ![0, -1, 3]; let w3 : V := ![1, -3, 0]
    dot w1 w1 = 10 ∧ dot w2 w2 = 10 ∧ dot w3 w3 = 10 ∧ dot w1 w2 = 3 ∧ dot w1 w3 = -3 ∧
      dot w2 w3 = 3 := by
  apply Grp5.paper_gram <;> assumption

-- from Spheroid13.lean
/-- Covolume 26: the determinant of the cube-coordinate basis is `−26` (each FCC cell has volume 2). -/
theorem paper_covolume : det3 !![-3, 0, 1; 0, -1, 3; 1, -3, 0] = -26 := by
  apply Grp5.paper_covolume <;> assumption

-- from Spheroid13b.lean
/-- `L13` is one of the eight. -/
theorem L13_good : L13.index = 13 ∧ DistinctMod S13 L13 := by
  apply Grp5.Spheroid13b.L13_good <;> assumption

-- from Spheroid13b.lean
/-- **The eight good sublattices are the turns of `L13`.** -/
theorem good_iff (H : AddSubgroup V) :
    (H.index = 13 ∧ DistinctMod S13 H) ↔ ∃ g ∈ rot24, H = L13.map (mv (toLat g)) := by
  apply Grp5.Spheroid13b.good_iff <;> assumption

-- from Spheroid13b.lean
/-- The 24 turns carry each of the eight to each other one. -/
theorem rot_transitive (H H' : AddSubgroup V) (hH : H.index = 13 ∧ DistinctMod S13 H)
    (hH' : H'.index = 13 ∧ DistinctMod S13 H') : ∃ g ∈ rot24, H.map (mv (toLat g)) = H' := by
  apply Grp5.Spheroid13b.rot_transitive <;> assumption

-- from Spheroid13b.lean
/-- The point group of the tiling: exactly the six `stab6` of the 48 cube symmetries keep `L13`. -/
theorem stab : ∀ g ∈ signed48, (L13.map (mv (toLat g)) = L13 ↔ g ∈ stab6) := by
  apply Grp5.Spheroid13b.stab <;> assumption

-- from Spheroid13b.lean
/-- The paper's three vectors span `L13`. -/
theorem basis_span : AddSubgroup.closure {u1, u2, u3} = L13 := by
  apply Grp5.Spheroid13b.basis_span <;> assumption

-- from Spheroid13b.lean
/-- No nonzero vector of `L13` is shorter than `√10`. -/
theorem shortest' (x : V) (hx : x ∈ L13) (hne : x ≠ 0) : 10 ≤ normSq x := by
  apply Grp5.Spheroid13b.shortest' <;> assumption

-- from Spheroid13b.lean
/-- Exactly 6 vectors of squared length 10. -/
theorem short10' : {x : V | x ∈ L13 ∧ normSq x = 10}.ncard = 6 := by
  apply Grp5.Spheroid13b.short10' <;> assumption

-- from Spheroid13b.lean
/-- Exactly 2 of squared length 12, `±(2,2,2)` in cube coordinates. -/
theorem short12' : {x : V | x ∈ L13 ∧ normSq x = 12}.ncard = 2 ∧
    (∀ x ∈ L13, normSq x = 12 → fccMap x = ![2, 2, 2] ∨ fccMap x = ![-2, -2, -2]) := by
  apply Grp5.Spheroid13b.short12' <;> assumption

-- from Spheroid13b.lean
/-- Exactly 6 of squared length 14. -/
theorem short14' : {x : V | x ∈ L13 ∧ normSq x = 14}.ncard = 6 := by
  apply Grp5.Spheroid13b.short14' <;> assumption

-- from Voronoi014.lean
theorem mem_blk_iff (y : V) : y ∈ blk ↔ (2 : ℤ) ∣ y 0 + y 1 + y 2 ∧ (13 : ℤ) ∣ y 0 + 9 * y 1 + 3 * y 2 := by
  apply Grp5.Voronoi014.mem_blk_iff <;> assumption

-- from Voronoi014.lean
theorem RV_short : List.ofFn RV = short14.map fccMap := by
  apply Grp5.Voronoi014.RV_short <;> assumption

-- from Voronoi014.lean
theorem RV_lengths : List.ofFn (fun k => nsq (RV k)) = [10, 10, 10, 10, 10, 10, 12, 12, 14, 14, 14, 14, 14, 14] := by
  apply Grp5.Voronoi014.RV_lengths <;> assumption

-- from Voronoi014.lean
/-- **The Voronoi cell is the solid of the 14 planes** of the shortest lattice vectors. -/
theorem vor_eq : vor = vorP := by
  apply Grp5.Voronoi014.vor_eq <;> assumption

-- from Voronoi014.lean
/-- **The facet vectors are exactly the 14 shortest lattice vectors.** -/
theorem facets_eq : facetVec = Set.range RV := by
  apply Grp5.Voronoi014.facets_eq <;> assumption

-- from Voronoi014.lean
/-- **The Voronoi cell of the block lattice has exactly 14 faces.** -/
theorem facets_card : facetVec.ncard = 14 := by
  apply Grp5.Voronoi014.facets_card <;> assumption

-- from Spheroid13c.lean
/-- **36 faces shared inside a block**: 72 ordered pairs, the centre's 12 faces among them. -/
theorem inner_faces : innerPairs.length = 72 ∧ (innerPairs.filter fun e => decide (e.1 = 0)).length = 12 := by
  apply Grp5.Spheroid13c.inner_faces <;> assumption

-- from Spheroid13c.lean
/-- **84 outer faces**, each against a cell of exactly one other block, never a centre, and on an outer piece. -/
theorem outer_faces : outerPairs.length = 84 ∧ ∀ e ∈ outerPairs, e.1 ≠ 0 ∧
    (B0.filter fun r => inBlkB (e.1 + e.2 - r)).length = 1 ∧ across (e.1 + e.2) ≠ 0 ∧ inBlkB (trans e) = true := by
  apply Grp5.Spheroid13c.outer_faces <;> assumption

-- from Spheroid13c.lean
/-- **54 faces against blocks at `√10`, 12 at `√12`, 18 at `√14`.** -/
theorem outer_by_length : (outerPairs.filter fun e => decide (nsq (trans e) = 10)).length = 54 ∧
    (outerPairs.filter fun e => decide (nsq (trans e) = 12)).length = 12 ∧
    (outerPairs.filter fun e => decide (nsq (trans e) = 14)).length = 18 := by
  apply Grp5.Spheroid13c.outer_by_length <;> assumption

-- from Spheroid13c.lean
/-- **Each block meets 14 others**: the translations across its outer faces are exactly the 14 vectors `RV k`. -/
theorem outer_blocks : (∀ e ∈ outerPairs, ∃ k, trans e = RV k) ∧ (∀ k, ∃ e ∈ outerPairs, trans e = RV k) := by
  apply Grp5.Spheroid13c.outer_blocks <;> assumption

-- from Spheroid13c.lean
/-- **The centres never meet**: no block translation is a neighbour vector. -/
theorem centres_apart : ∀ t ∈ blk, t ∉ nb := by
  apply Grp5.Spheroid13c.centres_apart <;> assumption

-- from Spheroid13c.lean
/-- **The centre's dihedral angles are all 120°**: its corners lie in the cell, and two faces `x · d = 1`, `x · e = 1` that
share two corners (an edge) have `d · e = 1` (normals at 60°); other pairs share at most one corner. -/
theorem rd_faces : (∀ x ∈ rdC, ∀ d ∈ nb, dot x d ≤ 2) ∧ ∀ d ∈ nb, ∀ e ∈ nb, d ≠ e →
    ((rdC.filter fun x => decide (dot x d = 2) && decide (dot x e = 2)).length = 2 ∧ dot d e = 1) ∨
    ((rdC.filter fun x => decide (dot x d = 2) && decide (dot x e = 2)).length ≤ 1 ∧ dot d e ≤ 0) := by
  apply Grp5.Spheroid13c.rd_faces <;> assumption

-- from Spheroid13c.lean
/-- **The outer pieces form one connected network**: any two outer cells (of any blocks) are joined by a chain of outer
cells, each sharing a face with the next. -/
theorem outer_connected : ∀ y z, Outer y → Outer z → Relation.ReflTransGen R y z := by
  apply Grp5.Spheroid13c.outer_connected <;> assumption

end Spheroid13RD
