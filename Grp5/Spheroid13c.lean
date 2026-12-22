module

public import Grp5.Voronoi014

@[expose] public section

/-!
# Record 014 (DICTO Spheroid-13 RD, §§3–5): how the blocks meet; the centre's angles; the outer network

Cube coordinates: the cells of the honeycomb are the points of even coordinate sum, two cells share a face when they differ by
one of the twelve vectors `nb` (`(±1, ±1, 0)` and permutations), the block is `B0 = 0 :: nb`, and the blocks are its
translates by the block lattice `blk`. Proved, for the block of thirteen cells (the face contacts are those of the
rhombic dodecahedra, which every reshaped piece keeps):
* `inner_faces`: 36 faces are shared inside a block (72 ordered pairs), the centre's 12 among them, so 24 among the twelve;
* `outer_faces`: the other 84 faces each lie against a cell of exactly one other block, never its centre, and belong to outer
  pieces; `outer_by_length`: 54 of them against blocks at `√10`, 12 at `√12`, 18 at `√14`; `outer_blocks`: the blocks met are
  exactly the 14 translates `RV k`, the same as the faces of the block lattice's Voronoi cell;
* `centres_apart`: no two block centres share a face;
* `rd_faces`: in the rhombic dodecahedron (the centre; doubled corners `rdC`) two faces sharing two corners (an edge) have
  normals at 60° (`d · e = 1` for `|d|² = |e|² = 2`), a dihedral angle of 120°, and other pairs share at most one corner;
* `outer_connected`: the outer cells of all blocks (the cells that are not block centres) form one connected network under
  shared faces.

With Claude (Anthropic).
-/

namespace Grp5.Spheroid13c

open Grp5 HNF Spheroid13b Voronoi014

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

/-- **36 faces shared inside a block**: 72 ordered pairs, the centre's 12 faces among them. -/
theorem inner_faces : innerPairs.length = 72 ∧ (innerPairs.filter fun e => decide (e.1 = 0)).length = 12 := by
  constructor <;> decide

/-- **84 outer faces**, each against a cell of exactly one other block, never a centre, and on an outer piece. -/
theorem outer_faces : outerPairs.length = 84 ∧ ∀ e ∈ outerPairs, e.1 ≠ 0 ∧
    (B0.filter fun r => inBlkB (e.1 + e.2 - r)).length = 1 ∧ across (e.1 + e.2) ≠ 0 ∧ inBlkB (trans e) = true := by
  constructor <;> decide

/-- **54 faces against blocks at `√10`, 12 at `√12`, 18 at `√14`.** -/
theorem outer_by_length : (outerPairs.filter fun e => decide (nsq (trans e) = 10)).length = 54 ∧
    (outerPairs.filter fun e => decide (nsq (trans e) = 12)).length = 12 ∧
    (outerPairs.filter fun e => decide (nsq (trans e) = 14)).length = 18 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Each block meets 14 others**: the translations across its outer faces are exactly the 14 vectors `RV k`. -/
theorem outer_blocks : (∀ e ∈ outerPairs, ∃ k, trans e = RV k) ∧ (∀ k, ∃ e ∈ outerPairs, trans e = RV k) := by
  constructor <;> decide

/-- **The centres never meet**: no block translation is a neighbour vector. -/
theorem centres_apart : ∀ t ∈ blk, t ∉ nb := by
  intro t ht hn
  rw [mem_blk_iff] at ht
  simp only [nb, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at ht

/-- The 14 corners of the rhombic dodecahedron `{x | x · d ≤ 1 for d ∈ nb}`, doubled. -/
def rdC : List V := [![2, 0, 0], ![-2, 0, 0], ![0, 2, 0], ![0, -2, 0], ![0, 0, 2], ![0, 0, -2], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]

/-- **The centre's dihedral angles are all 120°**: its corners lie in the cell, and two faces `x · d = 1`, `x · e = 1` that
share two corners (an edge) have `d · e = 1` (normals at 60°); other pairs share at most one corner. -/
theorem rd_faces : (∀ x ∈ rdC, ∀ d ∈ nb, dot x d ≤ 2) ∧ ∀ d ∈ nb, ∀ e ∈ nb, d ≠ e →
    ((rdC.filter fun x => decide (dot x d = 2) && decide (dot x e = 2)).length = 2 ∧ dot d e = 1) ∨
    ((rdC.filter fun x => decide (dot x d = 2) && decide (dot x e = 2)).length ≤ 1 ∧ dot d e ≤ 0) := by
  constructor <;> decide

/-- An outer cell: a cell of the honeycomb that is not a block centre. -/
def Outer (y : V) : Prop := (2 : ℤ) ∣ y 0 + y 1 + y 2 ∧ ¬ (13 : ℤ) ∣ y 0 + 9 * y 1 + 3 * y 2
/-- Two outer cells sharing a face. -/
def R (y z : V) : Prop := Outer y ∧ Outer z ∧ z - y ∈ nb

instance : DecidablePred Outer := fun y => by unfold Outer; infer_instance

def pathOK : List V → Bool
  | a :: b :: l => decide (Outer a) && decide (Outer b) && decide (b - a ∈ nb) && pathOK (b :: l)
  | _ => true

lemma reach_of_path : ∀ (l : List V) (a z : V), pathOK l = true → l.head? = some a → l.getLast? = some z →
    Relation.ReflTransGen R a z
  | [], _, _, _, h, _ => by simp at h
  | [b], a, z, _, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    subst h1; subst h2; exact .refl
  | b :: c :: l, a, z, hp, h1, h2 => by
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨ha, hb⟩, hd⟩, hrest⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have h3 : (c :: l).getLast? = some z := by
      rw [List.getLast?_cons_cons] at h2; exact h2
    exact .head ⟨ha, hb, hd⟩ (reach_of_path (c :: l) c z hrest rfl h3)

lemma outer_add (c y : V) (hc : c ∈ blk) : Outer (y + c) ↔ Outer y := by
  rw [mem_blk_iff] at hc
  simp only [Outer, Pi.add_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, fun h => h2 (by omega)⟩

lemma rtg_add (c : V) (hc : c ∈ blk) {y z : V} (h : Relation.ReflTransGen R y z) :
    Relation.ReflTransGen R (y + c) (z + c) := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    exact ih.tail ⟨(outer_add c _ hc).2 hab.1, (outer_add c _ hc).2 hab.2.1,
      by rw [add_sub_add_right_eq_sub]; exact hab.2.2⟩

lemma nb_neg : ∀ d ∈ nb, -d ∈ nb := by decide

lemma rtg_symm {y z : V} (h : Relation.ReflTransGen R y z) : Relation.ReflTransGen R z y := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact Relation.ReflTransGen.head ⟨hab.2.1, hab.1, by rw [← neg_sub]; exact nb_neg _ hab.2.2⟩ ih

def p0 : V := ![1, 1, 0]
def locPaths : List (List V) := [[![1, 1, 0]], [![1, 1, 0], ![2, 0, 0], ![1, -1, 0]], [![1, 1, 0], ![0, 2, 0], ![-1, 1, 0]], [![1, 1, 0], ![0, 1, 1], ![-1, 0, 1], ![-1, -1, 0]], [![1, 1, 0], ![1, 0, 1]], [![1, 1, 0], ![1, 0, -1]], [![1, 1, 0], ![0, 1, 1], ![-1, 0, 1]], [![1, 1, 0], ![0, 1, -1], ![-1, 0, -1]], [![1, 1, 0], ![0, 1, 1]], [![1, 1, 0], ![0, 1, -1]], [![1, 1, 0], ![1, 0, 1], ![0, -1, 1]], [![1, 1, 0], ![1, 0, -1], ![0, -1, -1]]]
def genPaths : List (List V) := [[![1, 1, 0], ![0, 2, 0], ![-1, 1, 0], ![-2, 1, 1]], [![1, 1, 0], ![2, 1, 1], ![1, 1, 2], ![1, 0, 3]], [![1, 1, 0], ![2, 0, 0], ![3, -1, 0], ![2, -2, 0]]]

lemma loc_ok : ∀ l ∈ locPaths, pathOK l = true := by decide
lemma loc_cover : ∀ p ∈ nb, ∃ l ∈ locPaths, l.head? = some p0 ∧ l.getLast? = some p := by decide
lemma gen_ok : ∀ l ∈ genPaths, pathOK l = true := by decide
lemma gen_cover : ∀ g ∈ [(![-3, 0, 1] : V), ![0, -1, 3], ![1, -3, 0]], ∃ l ∈ genPaths, l.head? = some p0 ∧
    l.getLast? = some (g + p0) := by decide

lemma loc (p : V) (hp : p ∈ nb) : Relation.ReflTransGen R p0 p := by
  obtain ⟨l, hl, h1, h2⟩ := loc_cover p hp
  exact reach_of_path l p0 p (loc_ok l hl) h1 h2

lemma gen (g : V) (hg : g ∈ [(![-3, 0, 1] : V), ![0, -1, 3], ![1, -3, 0]]) : Relation.ReflTransGen R p0 (g + p0) := by
  obtain ⟨l, hl, h1, h2⟩ := gen_cover g hg
  exact reach_of_path l p0 (g + p0) (gen_ok l hl) h1 h2

lemma blk_closure : AddSubgroup.closure {(![-3, 0, 1] : V), ![0, -1, 3], ![1, -3, 0]} = blk := by
  obtain ⟨h1, h2, h3⟩ := paper_basis_cube
  rw [blk, ← basis_span, AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    h1, h2, h3]

lemma reach_blk (c : V) (hc : c ∈ blk) : Relation.ReflTransGen R p0 (c + p0) := by
  rw [← blk_closure] at hc
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    apply gen
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  | zero => rw [zero_add]
  | add x y hx hy ihx ihy =>
    have hxb : x ∈ blk := blk_closure ▸ hx
    have h := rtg_add x hxb ihy
    rw [show p0 + x = x + p0 by abel, show y + p0 + x = x + y + p0 by abel] at h
    exact ihx.trans h
  | neg x hx ih =>
    have hxb : x ∈ blk := blk_closure ▸ hx
    have h := rtg_add (-x) (neg_mem hxb) ih
    rw [show x + p0 + -x = p0 by abel, show p0 + -x = -x + p0 by abel] at h
    exact rtg_symm h

lemma decomp (y : V) (hy : Outer y) : ∃ c ∈ blk, ∃ p ∈ nb, y = c + p := by
  obtain ⟨h2, h13⟩ := hy
  have : (y 0 + 9 * y 1 + 3 * y 2) % 13 = 1 ∨ (y 0 + 9 * y 1 + 3 * y 2) % 13 = 2 ∨
      (y 0 + 9 * y 1 + 3 * y 2) % 13 = 3 ∨ (y 0 + 9 * y 1 + 3 * y 2) % 13 = 4 ∨
      (y 0 + 9 * y 1 + 3 * y 2) % 13 = 5 ∨ (y 0 + 9 * y 1 + 3 * y 2) % 13 = 6 ∨
      (y 0 + 9 * y 1 + 3 * y 2) % 13 = 7 ∨ (y 0 + 9 * y 1 + 3 * y 2) % 13 = 8 ∨
      (y 0 + 9 * y 1 + 3 * y 2) % 13 = 9 ∨ (y 0 + 9 * y 1 + 3 * y 2) % 13 = 10 ∨
      (y 0 + 9 * y 1 + 3 * y 2) % 13 = 11 ∨ (y 0 + 9 * y 1 + 3 * y 2) % 13 = 12 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨y - ![0, -1, -1], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![0, -1, -1], by decide, by abel⟩
  · exact ⟨y - ![-1, 0, 1], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![-1, 0, 1], by decide, by abel⟩
  · exact ⟨y - ![-1, -1, 0], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![-1, -1, 0], by decide, by abel⟩
  · exact ⟨y - ![1, 0, 1], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![1, 0, 1], by decide, by abel⟩
  · exact ⟨y - ![1, -1, 0], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![1, -1, 0], by decide, by abel⟩
  · exact ⟨y - ![0, 1, -1], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![0, 1, -1], by decide, by abel⟩
  · exact ⟨y - ![0, -1, 1], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![0, -1, 1], by decide, by abel⟩
  · exact ⟨y - ![-1, 1, 0], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![-1, 1, 0], by decide, by abel⟩
  · exact ⟨y - ![-1, 0, -1], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![-1, 0, -1], by decide, by abel⟩
  · exact ⟨y - ![1, 1, 0], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![1, 1, 0], by decide, by abel⟩
  · exact ⟨y - ![1, 0, -1], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![1, 0, -1], by decide, by abel⟩
  · exact ⟨y - ![0, 1, 1], by rw [mem_blk_iff]; refine ⟨?_, ?_⟩ <;> simp <;> omega,
      ![0, 1, 1], by decide, by abel⟩

/-- **The outer pieces form one connected network**: any two outer cells (of any blocks) are joined by a chain of outer
cells, each sharing a face with the next. -/
theorem outer_connected : ∀ y z, Outer y → Outer z → Relation.ReflTransGen R y z := by
  suffices h : ∀ y, Outer y → Relation.ReflTransGen R p0 y from fun y z hy hz => (rtg_symm (h y hy)).trans (h z hz)
  intro y hy
  obtain ⟨c, hc, p, hp, rfl⟩ := decomp y hy
  have h2 := rtg_add c hc (loc p hp)
  rw [add_comm p0 c, add_comm p c] at h2
  exact (reach_blk c hc).trans h2

end Grp5.Spheroid13c
