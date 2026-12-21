module

public import Grp5.Spheroid13

@[expose] public section

/-!
# Record 014 (DICTO Spheroid-13 RD, §1): the paper's lattice by its congruence

The results of `Spheroid13.lean` restated for the paper's lattice written as Kovačević's congruence,
`L13 = {x : x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)}` in lattice coordinates (`L13_eq`: it is `h0.lat`), with no Hermite normal
forms in the statements:

* `good_iff`: the sublattices of index 13 modulo which the thirteen block points are distinct are exactly the images
  of `L13` under the 24 turns of the cube (one arrangement); `rot_transitive`: the turns carry any of them to any other;
* `L13_good`, `stab`, `basis_span`, `shortest`, `short10`, `short12`, `short14_count`: `L13` is one of them, its point
  group among the 48 cube symmetries is `stab6`, the paper's basis spans it, and its shortest vectors are 6 + 2 + 6.

With Claude (Anthropic).
-/

namespace Grp5.Spheroid13b

open Grp5 HNF

/-- **The paper's block lattice** in lattice coordinates: `x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)`. -/
def L13 : AddSubgroup V where
  carrier := {x | (13 : ℤ) ∣ x 0 + 3 * x 1 + 9 * x 2}
  add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ =>
    ⟨a + b, show x 0 + y 0 + 3 * (x 1 + y 1) + 9 * (x 2 + y 2) = 13 * (a + b) by linear_combination ha + hb⟩
  zero_mem' := ⟨0, show (0 : ℤ) + 3 * 0 + 9 * 0 = 13 * 0 by norm_num⟩
  neg_mem' := fun {x} ⟨a, ha⟩ => ⟨-a, show -x 0 + 3 * -x 1 + 9 * -x 2 = 13 * -a by linear_combination -ha⟩

theorem mem_L13 (x : V) : x ∈ L13 ↔ (13 : ℤ) ∣ x 0 + 3 * x 1 + 9 * x 2 := Iff.rfl

theorem L13_eq : L13 = h0.lat := by
  ext x; rw [mem_L13, h0_mem_iff]

theorem rot_check : ∀ g ∈ rot24, ∃ h ∈ good8, mapsTo g h0 h = true := by decide

/-- **The eight good sublattices are the turns of `L13`.** -/
theorem good_iff (H : AddSubgroup V) :
    (H.index = 13 ∧ DistinctMod S13 H) ↔ ∃ g ∈ rot24, H = L13.map (mv (toLat g)) := by
  rw [good13_iff, L13_eq]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨g, hg, he⟩ := good8_rot_transitive h0 h0_good h hh
    exact ⟨g, hg, he.symm⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hm⟩ := rot_check g hg
    exact ⟨h, hh, (mapsTo_iff g (List.mem_of_mem_filter hg) h0 h (by decide) (good8_valid h hh)).1 hm⟩

/-- The 24 turns carry each of the eight to each other one. -/
theorem rot_transitive (H H' : AddSubgroup V) (hH : H.index = 13 ∧ DistinctMod S13 H)
    (hH' : H'.index = 13 ∧ DistinctMod S13 H') : ∃ g ∈ rot24, H.map (mv (toLat g)) = H' := by
  obtain ⟨h, hh, rfl⟩ := (good13_iff H).1 hH
  obtain ⟨h', hh', rfl⟩ := (good13_iff H').1 hH'
  exact good8_rot_transitive h hh h' hh'

/-- `L13` is one of the eight. -/
theorem L13_good : L13.index = 13 ∧ DistinctMod S13 L13 := by
  rw [good13_iff]; exact ⟨h0, h0_good, L13_eq⟩

/-- The point group of the tiling: exactly the six `stab6` of the 48 cube symmetries keep `L13`. -/
theorem stab : ∀ g ∈ signed48, (L13.map (mv (toLat g)) = L13 ↔ g ∈ stab6) := by
  rw [L13_eq]; exact stab_h0

/-- The paper's three vectors span `L13`. -/
theorem basis_span : AddSubgroup.closure {u1, u2, u3} = L13 := by
  rw [L13_eq]; exact paper_basis_span

/-- No nonzero vector of `L13` is shorter than `√10`. -/
theorem shortest' (x : V) (hx : x ∈ L13) (hne : x ≠ 0) : 10 ≤ normSq x := by
  rw [L13_eq] at hx; exact shortest x hx hne

/-- Exactly 6 vectors of squared length 10. -/
theorem short10' : {x : V | x ∈ L13 ∧ normSq x = 10}.ncard = 6 := by
  rw [L13_eq]; exact short10

/-- Exactly 2 of squared length 12, `±(2,2,2)` in cube coordinates. -/
theorem short12' : {x : V | x ∈ L13 ∧ normSq x = 12}.ncard = 2 ∧
    (∀ x ∈ L13, normSq x = 12 → fccMap x = ![2, 2, 2] ∨ fccMap x = ![-2, -2, -2]) := by
  rw [L13_eq]; exact short12

/-- Exactly 6 of squared length 14. -/
theorem short14' : {x : V | x ∈ L13 ∧ normSq x = 14}.ncard = 6 := by
  rw [L13_eq]; exact short14_count

end Grp5.Spheroid13b
