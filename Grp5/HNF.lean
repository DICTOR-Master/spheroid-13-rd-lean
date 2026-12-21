module

public import Mathlib

@[expose] public section

/-!
# Sublattices of `ℤ³` of finite index, in Hermite normal form

Claims-sweep entry group 5 (lattice counts). Every subgroup `H ≤ ℤ³` of finite index `k` is the
span of the rows `(a, b, c)`, `(0, d, e)`, `(0, 0, f)` of exactly one Hermite normal form with
`a d f = k`, `0 ≤ b < d`, `0 ≤ c, e < f` (`exists_unique_hnf`), and that span has index `a d f`
(`index_lat`). So the sublattices of index `k` are counted by a finite list (`ncard_index_eq`), and
membership is decided by the reduction `red` (`mem_lat_iff_red`). Everything below is general; the
finite counts in the other files are evaluated by `decide` on this exact integer data.
-/

namespace Grp5

/-- Integer vectors with three coordinates. -/
abbrev V := Fin 3 → ℤ

/-- Hermite normal form data: rows `(a, b, c)`, `(0, d, e)`, `(0, 0, f)`. -/
structure HNF where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
deriving DecidableEq, Repr

namespace HNF

/-- The normalisation conditions. -/
def Valid (h : HNF) : Prop :=
  0 < h.a ∧ 0 < h.d ∧ 0 < h.f ∧ h.b < h.d ∧ h.c < h.f ∧ h.e < h.f

instance (h : HNF) : Decidable h.Valid := by unfold Valid; infer_instance

/-- The rows. -/
def r1 (h : HNF) : V := ![(h.a : ℤ), h.b, h.c]
def r2 (h : HNF) : V := ![0, (h.d : ℤ), h.e]
def r3 (h : HNF) : V := ![0, 0, (h.f : ℤ)]

/-- The sublattice spanned by the rows. -/
def lat (h : HNF) : AddSubgroup V where
  carrier := {x | ∃ p q r : ℤ, x = p • h.r1 + q • h.r2 + r • h.r3}
  add_mem' := by
    rintro x y ⟨p, q, r, rfl⟩ ⟨p', q', r', rfl⟩
    exact ⟨p + p', q + q', r + r', by simp only [add_smul]; abel⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨p, q, r, rfl⟩
    exact ⟨-p, -q, -r, by simp only [neg_smul]; abel⟩

theorem mem_lat_iff (h : HNF) (x : V) :
    x ∈ h.lat ↔ ∃ p q r : ℤ, x 0 = p * h.a ∧ x 1 = p * h.b + q * h.d ∧
      x 2 = p * h.c + q * h.e + r * h.f := by
  constructor
  · rintro ⟨p, q, r, rfl⟩
    exact ⟨p, q, r, by simp [r1, r2, r3], by simp [r1, r2, r3], by simp [r1, r2, r3]⟩
  · rintro ⟨p, q, r, h0, h1, h2⟩
    refine ⟨p, q, r, ?_⟩
    funext i
    fin_cases i <;> simp [r1, r2, r3, h0, h1, h2]

/-- Reduction of a vector to its representative in the box `[0,a) × [0,d) × [0,f)`. -/
def red (h : HNF) (x : V) : V :=
  ![x 0 % (h.a : ℤ), (x 1 - x 0 / (h.a : ℤ) * h.b) % (h.d : ℤ),
    (x 2 - x 0 / (h.a : ℤ) * h.c - (x 1 - x 0 / (h.a : ℤ) * h.b) / (h.d : ℤ) * h.e) % (h.f : ℤ)]

theorem vec3_ext {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem red0 (h : HNF) (x : V) : h.red x 0 = x 0 % (h.a : ℤ) := rfl
theorem red1 (h : HNF) (x : V) :
    h.red x 1 = (x 1 - x 0 / (h.a : ℤ) * h.b) % (h.d : ℤ) := rfl
theorem red2 (h : HNF) (x : V) : h.red x 2 =
    (x 2 - x 0 / (h.a : ℤ) * h.c - (x 1 - x 0 / (h.a : ℤ) * h.b) / (h.d : ℤ) * h.e) % (h.f : ℤ) := rfl

theorem sub_red_mem (h : HNF) (x : V) : x - h.red x ∈ h.lat := by
  rw [mem_lat_iff]
  refine ⟨x 0 / h.a, (x 1 - x 0 / (h.a : ℤ) * h.b) / h.d,
    (x 2 - x 0 / (h.a : ℤ) * h.c - (x 1 - x 0 / (h.a : ℤ) * h.b) / (h.d : ℤ) * h.e) / h.f, ?_, ?_, ?_⟩ <;>
  simp only [red, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Int.emod_def] <;> ring

/-- Adding a lattice vector does not change the reduction. -/
theorem red_add_mem (h : HNF) (hv : h.Valid) (x v : V) (hvm : v ∈ h.lat) :
    h.red (x + v) = h.red x := by
  obtain ⟨ha, hd, hf, -⟩ := hv
  obtain ⟨p, q, r, h0, h1, h2⟩ := (mem_lat_iff h v).1 hvm
  have ha' : (h.a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd' : (h.d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hf' : (h.f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
  have e0 : (x 0 + v 0) / (h.a : ℤ) = x 0 / h.a + p := by
    rw [h0, Int.add_mul_ediv_right _ _ ha']
  have e1 : (x 1 + v 1 - (x 0 + v 0) / (h.a : ℤ) * h.b) = (x 1 - x 0 / (h.a : ℤ) * h.b) + q * h.d := by
    rw [e0, h1]; ring
  have e1' : (x 1 + v 1 - (x 0 + v 0) / (h.a : ℤ) * h.b) / (h.d : ℤ) =
      (x 1 - x 0 / (h.a : ℤ) * h.b) / h.d + q := by
    rw [e1, Int.add_mul_ediv_right _ _ hd']
  have e2 : x 2 + v 2 - (x 0 + v 0) / (h.a : ℤ) * h.c -
      (x 1 + v 1 - (x 0 + v 0) / (h.a : ℤ) * h.b) / (h.d : ℤ) * h.e =
      (x 2 - x 0 / (h.a : ℤ) * h.c - (x 1 - x 0 / (h.a : ℤ) * h.b) / (h.d : ℤ) * h.e) + r * h.f := by
    rw [e1', e0, h2]; ring
  refine vec3_ext ?_ ?_ ?_
  · simp only [red0, Pi.add_apply, h0, Int.add_mul_emod_self_right]
  · simp only [red1, Pi.add_apply]
    rw [e1, Int.add_mul_emod_self_right]
  · simp only [red2, Pi.add_apply]
    rw [e2, Int.add_mul_emod_self_right]

theorem red_eq_zero_of_mem (h : HNF) (hv : h.Valid) (x : V) (hx : x ∈ h.lat) : h.red x = 0 := by
  have := red_add_mem h hv 0 x hx
  rw [zero_add] at this
  rw [this]
  refine vec3_ext ?_ ?_ ?_ <;> simp [red0, red1, red2]

/-- Membership is decided by the reduction. -/
theorem mem_lat_iff_red (h : HNF) (hv : h.Valid) (x : V) : x ∈ h.lat ↔ h.red x = 0 := by
  refine ⟨red_eq_zero_of_mem h hv x, fun hr => ?_⟩
  have := sub_red_mem h x
  rwa [hr, sub_zero] at this

theorem red_bounds (h : HNF) (hv : h.Valid) (x : V) :
    0 ≤ h.red x 0 ∧ h.red x 0 < h.a ∧ 0 ≤ h.red x 1 ∧ h.red x 1 < h.d ∧
      0 ≤ h.red x 2 ∧ h.red x 2 < h.f := by
  obtain ⟨ha, hd, hf, -⟩ := hv
  have ha' : (0 : ℤ) < h.a := by exact_mod_cast ha
  have hd' : (0 : ℤ) < h.d := by exact_mod_cast hd
  have hf' : (0 : ℤ) < h.f := by exact_mod_cast hf
  simp only [red0, red1, red2]
  exact ⟨Int.emod_nonneg _ ha'.ne', Int.emod_lt_of_pos _ ha', Int.emod_nonneg _ hd'.ne',
    Int.emod_lt_of_pos _ hd', Int.emod_nonneg _ hf'.ne', Int.emod_lt_of_pos _ hf'⟩

theorem red_box (h : HNF) (x : V) (h0 : 0 ≤ x 0) (h0' : x 0 < h.a) (h1 : 0 ≤ x 1) (h1' : x 1 < h.d)
    (h2 : 0 ≤ x 2) (h2' : x 2 < h.f) : h.red x = x := by
  have q0 : x 0 / (h.a : ℤ) = 0 := Int.ediv_eq_zero_of_lt h0 h0'
  have q1 : x 1 / (h.d : ℤ) = 0 := Int.ediv_eq_zero_of_lt h1 h1'
  refine vec3_ext ?_ ?_ ?_
  · simp [red0, Int.emod_eq_of_lt h0 h0']
  · simp [red1, q0, Int.emod_eq_of_lt h1 h1']
  · simp [red2, q0, q1, Int.emod_eq_of_lt h2 h2']

/-- The quotient by `lat h` is the box. -/
def quotEquiv (h : HNF) (hv : h.Valid) : V ⧸ h.lat ≃ Fin h.a × Fin h.d × Fin h.f where
  toFun := Quotient.lift (fun x =>
      (⟨(h.red x 0).toNat, by have := red_bounds h hv x; omega⟩,
       ⟨(h.red x 1).toNat, by have := red_bounds h hv x; omega⟩,
       ⟨(h.red x 2).toNat, by have := red_bounds h hv x; omega⟩))
    (by
      intro x y hxy
      have hm : -x + y ∈ h.lat := QuotientAddGroup.leftRel_apply.mp hxy
      have : h.red y = h.red x := by
        have := red_add_mem h hv x (-x + y) hm
        rwa [add_neg_cancel_left] at this
      simp only [this])
  invFun t := QuotientAddGroup.mk ![(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]
  left_inv := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      have hb := red_bounds h hv x
      have hrep : (![((h.red x 0).toNat : ℤ), ((h.red x 1).toNat : ℤ), ((h.red x 2).toNat : ℤ)] : V)
          = h.red x := by
        refine vec3_ext ?_ ?_ ?_
        · show ((h.red x 0).toNat : ℤ) = h.red x 0; exact Int.toNat_of_nonneg hb.1
        · show ((h.red x 1).toNat : ℤ) = h.red x 1; exact Int.toNat_of_nonneg hb.2.2.1
        · show ((h.red x 2).toNat : ℤ) = h.red x 2; exact Int.toNat_of_nonneg hb.2.2.2.2.1
      show (QuotientAddGroup.mk ![((h.red x 0).toNat : ℤ), ((h.red x 1).toNat : ℤ),
        ((h.red x 2).toNat : ℤ)] : V ⧸ h.lat) = QuotientAddGroup.mk x
      rw [hrep, QuotientAddGroup.eq]
      convert sub_red_mem h x using 1
      abel
  right_inv := by
    rintro ⟨i, j, k⟩
    have hr := red_box h ![(i : ℤ), (j : ℤ), (k : ℤ)] (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)
    simp only [Quotient.lift_mk, hr]
    ext <;> simp

/-- The index of the span of a Hermite normal form is `a d f`. -/
theorem index_lat (h : HNF) (hv : h.Valid) : h.lat.index = h.a * h.d * h.f := by
  rw [AddSubgroup.index_eq_card, Nat.card_congr (quotEquiv h hv)]
  simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, mul_assoc]

/-! ## Existence: every finite-index subgroup is spanned by a Hermite normal form -/

private theorem vec_ext (x : V) : x = ![x 0, x 1, x 2] := by
  refine vec3_ext ?_ ?_ ?_ <;> rfl

theorem exists_hnf (H : AddSubgroup V) (hk : H.index ≠ 0) :
    ∃ h : HNF, h.Valid ∧ H = h.lat := by
  classical
  set k := H.index with hkdef
  have kpos : 0 < k := Nat.pos_of_ne_zero hk
  have hmul : ∀ x : V, (k : ℤ) • x ∈ H := by
    intro x
    have := AddSubgroup.nsmul_index_mem H x
    rwa [natCast_zsmul]
  -- f
  have ex3 : ∃ f : ℕ, 0 < f ∧ (![0, 0, (f : ℤ)] : V) ∈ H :=
    ⟨k, kpos, by convert hmul ![0, 0, 1] using 1; refine vec3_ext ?_ ?_ ?_ <;> simp⟩
  -- d
  have ex2 : ∃ d : ℕ, 0 < d ∧ ∃ e : ℤ, (![0, (d : ℤ), e] : V) ∈ H :=
    ⟨k, kpos, 0, by convert hmul ![0, 1, 0] using 1; refine vec3_ext ?_ ?_ ?_ <;> simp⟩
  have ex1 : ∃ a : ℕ, 0 < a ∧ ∃ b c : ℤ, (![(a : ℤ), b, c] : V) ∈ H :=
    ⟨k, kpos, 0, 0, by convert hmul ![1, 0, 0] using 1; refine vec3_ext ?_ ?_ ?_ <;> simp⟩
  set f := Nat.find ex3 with hfdef
  set d := Nat.find ex2 with hddef
  set a := Nat.find ex1 with hadef
  obtain ⟨fpos, hf3⟩ := Nat.find_spec ex3
  obtain ⟨dpos, e0, he0⟩ := Nat.find_spec ex2
  obtain ⟨apos, b0, c0, hbc⟩ := Nat.find_spec ex1
  rw [← hfdef] at fpos hf3
  rw [← hddef] at dpos he0
  rw [← hadef] at apos hbc
  have fz : (0 : ℤ) < f := by exact_mod_cast fpos
  have dz : (0 : ℤ) < d := by exact_mod_cast dpos
  have az : (0 : ℤ) < a := by exact_mod_cast apos
  -- normalised rows
  set e : ℤ := e0 % f with hedef
  have row2 : (![0, (d : ℤ), e] : V) ∈ H := by
    have := H.sub_mem he0 (H.zsmul_mem hf3 (e0 / f))
    convert this using 1
    refine vec3_ext ?_ ?_ ?_ <;> simp [hedef, Int.emod_def] <;> ring
  set b : ℤ := b0 % d with hbdef
  set c1 : ℤ := c0 - b0 / d * e with hc1def
  set c : ℤ := c1 % f with hcdef
  have row1 : (![(a : ℤ), b, c] : V) ∈ H := by
    have s1 := H.sub_mem hbc (H.zsmul_mem row2 (b0 / d))
    have s2 := H.sub_mem s1 (H.zsmul_mem hf3 (c1 / f))
    convert s2 using 1
    refine vec3_ext ?_ ?_ ?_ <;> simp [hbdef, hcdef, hc1def, Int.emod_def] <;> ring
  have e_nn : 0 ≤ e := Int.emod_nonneg _ fz.ne'
  have e_lt : e < f := Int.emod_lt_of_pos _ fz
  have b_nn : 0 ≤ b := Int.emod_nonneg _ dz.ne'
  have b_lt : b < d := Int.emod_lt_of_pos _ dz
  have c_nn : 0 ≤ c := Int.emod_nonneg _ fz.ne'
  have c_lt : c < f := Int.emod_lt_of_pos _ fz
  refine ⟨⟨a, b.toNat, c.toNat, d, e.toNat, f⟩, ⟨apos, dpos, fpos, show b.toNat < d by omega,
    show c.toNat < f by omega, show e.toNat < f by omega⟩, ?_⟩
  have hb' : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg b_nn
  have hc' : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg c_nn
  have he' : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg e_nn
  apply le_antisymm
  · -- H ≤ lat
    intro x hx
    rw [mem_lat_iff]
    simp only [hb', hc', he']
    set q1 := x 0 / a
    set y : V := x - q1 • ![(a : ℤ), b, c]
    have hy : y ∈ H := H.sub_mem hx (H.zsmul_mem row1 q1)
    have y0 : y 0 = x 0 % a := by
      show x 0 - q1 * (a : ℤ) = _; rw [Int.emod_def]; ring
    have y0z : y 0 = 0 := by
      by_contra hne
      have hpos : 0 < y 0 := lt_of_le_of_ne (by rw [y0]; exact Int.emod_nonneg _ az.ne') (Ne.symm hne)
      have hlt : y 0 < a := by rw [y0]; exact Int.emod_lt_of_pos _ az
      have hmin := Nat.find_min ex1 (m := (y 0).toNat) (by omega)
      apply hmin
      refine ⟨by omega, y 1, y 2, ?_⟩
      have : (((y 0).toNat : ℕ) : ℤ) = y 0 := Int.toNat_of_nonneg hpos.le
      rw [this, ← vec_ext]; exact hy
    set q2 := y 1 / d
    set z : V := y - q2 • ![0, (d : ℤ), e]
    have hz : z ∈ H := H.sub_mem hy (H.zsmul_mem row2 q2)
    have z0 : z 0 = 0 := by show y 0 - q2 * 0 = 0; rw [y0z]; ring
    have z1 : z 1 = y 1 % d := by
      show y 1 - q2 * (d : ℤ) = _; rw [Int.emod_def]; ring
    have z1z : z 1 = 0 := by
      by_contra hne
      have hpos : 0 < z 1 := lt_of_le_of_ne (by rw [z1]; exact Int.emod_nonneg _ dz.ne') (Ne.symm hne)
      have hlt : z 1 < d := by rw [z1]; exact Int.emod_lt_of_pos _ dz
      have hmin := Nat.find_min ex2 (m := (z 1).toNat) (by omega)
      apply hmin
      refine ⟨by omega, z 2, ?_⟩
      have : (((z 1).toNat : ℕ) : ℤ) = z 1 := Int.toNat_of_nonneg hpos.le
      rw [this, ← z0, ← vec_ext]; exact hz
    set q3 := z 2 / f
    set w : V := z - q3 • ![0, 0, (f : ℤ)]
    have hw : w ∈ H := H.sub_mem hz (H.zsmul_mem hf3 q3)
    have w2 : w 2 = z 2 % f := by
      show z 2 - q3 * (f : ℤ) = _; rw [Int.emod_def]; ring
    have w2z : w 2 = 0 := by
      by_contra hne
      have hpos : 0 < w 2 := lt_of_le_of_ne (by rw [w2]; exact Int.emod_nonneg _ fz.ne') (Ne.symm hne)
      have hlt : w 2 < f := by rw [w2]; exact Int.emod_lt_of_pos _ fz
      have hmin := Nat.find_min ex3 (m := (w 2).toNat) (by omega)
      apply hmin
      refine ⟨by omega, ?_⟩
      have : (((w 2).toNat : ℕ) : ℤ) = w 2 := Int.toNat_of_nonneg hpos.le
      have w0 : w 0 = 0 := by show z 0 - q3 * 0 = 0; rw [z0]; ring
      have w1 : w 1 = 0 := by show z 1 - q3 * 0 = 0; rw [z1z]; ring
      have hw' : (![0, 0, w 2] : V) = w := vec3_ext w0.symm w1.symm rfl
      rw [this, hw']; exact hw
    refine ⟨q1, q2, q3, ?_, ?_, ?_⟩
    · have : x 0 - q1 * (a : ℤ) = 0 := y0z
      linarith
    · have : x 1 - q1 * b - q2 * (d : ℤ) = 0 := z1z
      linarith
    · have : x 2 - q1 * c - q2 * e - q3 * (f : ℤ) = 0 := w2z
      linarith
  · -- lat ≤ H
    rintro x ⟨p, q, r, rfl⟩
    refine H.add_mem (H.add_mem (H.zsmul_mem ?_ p) (H.zsmul_mem ?_ q)) (H.zsmul_mem ?_ r)
    · convert row1 using 1; refine vec3_ext ?_ ?_ ?_ <;> simp [r1, hb', hc']
    · convert row2 using 1; refine vec3_ext ?_ ?_ ?_ <;> simp [r2, he']
    · exact hf3

/-! ## Uniqueness -/

private theorem pos_eq_of_mul {f f' r r' : ℤ} (hf : 0 < f) (hf' : 0 < f') (h1 : f' = r * f)
    (h2 : f = r' * f') : f = f' := by
  have hr : 0 < r := by
    by_contra hh; push Not at hh; nlinarith
  have hr' : 0 < r' := by
    by_contra hh; push Not at hh; nlinarith
  nlinarith

private theorem eq_of_box {x y m r : ℤ} (hm : 0 < m) (hx : 0 ≤ x) (hx' : x < m) (hy : 0 ≤ y)
    (hy' : y < m) (h : y = x + r * m) : y = x ∧ r = 0 := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · exfalso; nlinarith
  · subst hr; simp at h; exact ⟨h, rfl⟩
  · exfalso; nlinarith

theorem eq_of_lat_eq {h g : HNF} (hv : h.Valid) (gv : g.Valid) (he : h.lat = g.lat) : h = g := by
  obtain ⟨ha, hd, hf, hb, hc, hee⟩ := hv
  obtain ⟨ga, gd, gf, gb, gc, gee⟩ := gv
  have mem_h : ∀ x, x ∈ g.lat → x ∈ h.lat := fun x hx => he ▸ hx
  have mem_g : ∀ x, x ∈ h.lat → x ∈ g.lat := fun x hx => he.symm ▸ hx
  have g3 := (mem_lat_iff h _).1 (mem_h g.r3 ⟨0, 0, 1, by simp⟩)
  have h3 := (mem_lat_iff g _).1 (mem_g h.r3 ⟨0, 0, 1, by simp⟩)
  have g2 := (mem_lat_iff h _).1 (mem_h g.r2 ⟨0, 1, 0, by simp⟩)
  have h2 := (mem_lat_iff g _).1 (mem_g h.r2 ⟨0, 1, 0, by simp⟩)
  have g1 := (mem_lat_iff h _).1 (mem_h g.r1 ⟨1, 0, 0, by simp⟩)
  have h1 := (mem_lat_iff g _).1 (mem_g h.r1 ⟨1, 0, 0, by simp⟩)
  simp only [r1, r2, r3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at g1 g2 g3 h1 h2 h3
  have az : (0 : ℤ) < h.a := by exact_mod_cast ha
  have dz : (0 : ℤ) < h.d := by exact_mod_cast hd
  have fz : (0 : ℤ) < h.f := by exact_mod_cast hf
  have az' : (0 : ℤ) < g.a := by exact_mod_cast ga
  have dz' : (0 : ℤ) < g.d := by exact_mod_cast gd
  have fz' : (0 : ℤ) < g.f := by exact_mod_cast gf
  -- f
  obtain ⟨p3, q3, r3', a3, b3, c3⟩ := g3
  obtain ⟨p3', q3', r3'', a3', b3', c3'⟩ := h3
  have p3z : p3 = 0 := by
    rcases mul_eq_zero.1 a3.symm with h | h
    · exact h
    · exact absurd h az.ne'
  have q3z : q3 = 0 := by
    subst p3z; simp at b3
    rcases b3 with h | h
    · exact h
    · exact absurd h (Nat.pos_iff_ne_zero.mp hd)
  have p3z' : p3' = 0 := by
    rcases mul_eq_zero.1 a3'.symm with h | h
    · exact h
    · exact absurd h az'.ne'
  have q3z' : q3' = 0 := by
    subst p3z'; simp at b3'
    rcases b3' with h | h
    · exact h
    · exact absurd h (Nat.pos_iff_ne_zero.mp gd)
  subst p3z q3z p3z' q3z'
  simp at c3 c3'
  have hff : (h.f : ℤ) = g.f := pos_eq_of_mul fz fz' c3 c3'
  -- d
  obtain ⟨p2, q2, r2', a2, b2, c2⟩ := g2
  obtain ⟨p2', q2', r2'', a2', b2', c2'⟩ := h2
  have p2z : p2 = 0 := by
    rcases mul_eq_zero.1 a2.symm with h | h
    · exact h
    · exact absurd h az.ne'
  have p2z' : p2' = 0 := by
    rcases mul_eq_zero.1 a2'.symm with h | h
    · exact h
    · exact absurd h az'.ne'
  subst p2z p2z'
  simp at b2 b2' c2 c2'
  have hdd : (h.d : ℤ) = g.d := pos_eq_of_mul dz dz' b2 b2'
  have q2one : q2 = 1 := by
    have : (g.d : ℤ) * 1 = g.d * q2 := by rw [← hdd] at b2 ⊢; linarith
    exact (mul_left_cancel₀ dz'.ne' this).symm
  subst q2one
  have hee' : (g.e : ℤ) = h.e := by
    have := eq_of_box (x := (h.e : ℤ)) (y := (g.e : ℤ)) (r := r2') fz (by positivity)
      (by exact_mod_cast hee) (by positivity) (by rw [hff]; exact_mod_cast gee) (by linarith)
    exact this.1
  -- a
  obtain ⟨p1, q1, r1', a1, b1, c1⟩ := g1
  obtain ⟨p1', q1', r1'', a1', b1', c1'⟩ := h1
  have haa : (h.a : ℤ) = g.a := pos_eq_of_mul az az' a1 a1'
  have p1one : p1 = 1 := by
    have : (g.a : ℤ) * 1 = g.a * p1 := by rw [← haa] at a1 ⊢; linarith
    exact (mul_left_cancel₀ az'.ne' this).symm
  subst p1one
  have hbb : (g.b : ℤ) = h.b ∧ q1 = 0 := eq_of_box dz (by positivity) (by exact_mod_cast hb)
    (by positivity) (by rw [hdd]; exact_mod_cast gb) (by linarith)
  obtain ⟨hbb, q1z⟩ := hbb
  subst q1z
  have hcc : (g.c : ℤ) = h.c := (eq_of_box (r := r1') fz (by positivity) (by exact_mod_cast hc)
    (by positivity) (by rw [hff]; exact_mod_cast gc) (by linarith)).1
  have e1 : h.a = g.a := by exact_mod_cast haa
  have e2 : h.b = g.b := by exact_mod_cast hbb.symm
  have e3 : h.c = g.c := by exact_mod_cast hcc.symm
  have e4 : h.d = g.d := by exact_mod_cast hdd
  have e5 : h.e = g.e := by exact_mod_cast hee'.symm
  have e6 : h.f = g.f := by exact_mod_cast hff
  cases h; cases g
  simp only [HNF.mk.injEq]
  exact ⟨e1, e2, e3, e4, e5, e6⟩

theorem exists_unique_hnf (H : AddSubgroup V) (hk : H.index ≠ 0) :
    ∃! h : HNF, h.Valid ∧ H = h.lat := by
  obtain ⟨h, hv, hH⟩ := exists_hnf H hk
  exact ⟨h, ⟨hv, hH⟩, fun g ⟨gv, gH⟩ => (eq_of_lat_eq hv gv (hH ▸ gH)).symm⟩

/-! ## The finite list of Hermite normal forms of index `k` -/

/-- All Hermite normal forms with `a d f = k`. -/
def hnfFinset (k : ℕ) : Finset HNF :=
  (Nat.divisors k).biUnion fun a =>
    (Nat.divisors (k / a)).biUnion fun d =>
      ((Finset.range d) ×ˢ (Finset.range (k / a / d)) ×ˢ (Finset.range (k / a / d))).image
        fun t => (⟨a, t.1, t.2.1, d, t.2.2, k / a / d⟩ : HNF)

theorem mem_hnfFinset {k : ℕ} (hk : 0 < k) (h : HNF) :
    h ∈ hnfFinset k ↔ h.Valid ∧ h.a * h.d * h.f = k := by
  constructor
  · intro hm
    simp only [hnfFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Nat.mem_divisors] at hm
    obtain ⟨a, ⟨hak, -⟩, d, ⟨hdk, hk'⟩, ⟨b, c, e⟩, ⟨hb, hc, he⟩, rfl⟩ := hm
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos hak hk
    have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hb)
    have hfpos : 0 < k / a / d := by omega
    refine ⟨⟨hapos, hdpos, hfpos, hb, hc, he⟩, ?_⟩
    simp only
    rw [mul_assoc, Nat.mul_div_cancel' hdk, Nat.mul_div_cancel' hak]
  · rintro ⟨⟨ha, hd, hf, hb, hc, he⟩, hk'⟩
    have hak : h.a ∣ k := ⟨h.d * h.f, by rw [← hk']; ring⟩
    have hka : k / h.a = h.d * h.f := by
      rw [← hk', mul_assoc, Nat.mul_div_cancel_left _ ha]
    have hdk : h.d ∣ k / h.a := ⟨h.f, hka⟩
    have hkf : k / h.a / h.d = h.f := by rw [hka, Nat.mul_div_cancel_left _ hd]
    simp only [hnfFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Nat.mem_divisors]
    refine ⟨h.a, ⟨hak, hk.ne'⟩, h.d, ⟨hdk, by rw [hka]; positivity⟩, ⟨h.b, h.c, h.e⟩,
      ⟨hb, by rw [hkf]; exact hc, by rw [hkf]; exact he⟩, ?_⟩
    rw [hkf]

/-- The sublattices of index `k` with a property `Q` are counted by the Hermite normal forms. -/
theorem ncard_index_eq (k : ℕ) (hk : 0 < k) (Q : AddSubgroup V → Prop) [DecidablePred Q] :
    {H : AddSubgroup V | H.index = k ∧ Q H}.ncard =
      ((hnfFinset k).filter fun h => Q h.lat).card := by
  have hset : {H : AddSubgroup V | H.index = k ∧ Q H} =
      (fun h : HNF => h.lat) '' ↑((hnfFinset k).filter fun h => Q h.lat) := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter]
    constructor
    · rintro ⟨hi, hq⟩
      obtain ⟨h, hv, rfl⟩ := exists_hnf H (by omega)
      refine ⟨h, ⟨(mem_hnfFinset hk h).2 ⟨hv, ?_⟩, hq⟩, rfl⟩
      rw [← index_lat h hv, hi]
    · rintro ⟨h, ⟨hm, hq⟩, rfl⟩
      obtain ⟨hv, hadf⟩ := (mem_hnfFinset hk h).1 hm
      exact ⟨by rw [index_lat h hv, hadf], hq⟩
  rw [hset, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro h hm g gm hhg
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hm gm
  exact eq_of_lat_eq ((mem_hnfFinset hk h).1 hm.1).1 ((mem_hnfFinset hk g).1 gm.1).1 hhg

end HNF

/-! ## Residue systems -/

/-- The points of `P` are pairwise distinct modulo `H`. -/
def DistinctMod (P : List V) (H : AddSubgroup V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x - y ∈ H → x = y

/-- Boolean form of `DistinctMod` for a Hermite normal form, by reduction. -/
def distinctB (P : List V) (h : HNF) : Bool :=
  P.all fun x => P.all fun y => (h.red (x - y) != 0) || (x == y)

theorem distinctB_iff (P : List V) (h : HNF) (hv : h.Valid) :
    distinctB P h = true ↔ DistinctMod P h.lat := by
  simp only [distinctB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    DistinctMod, HNF.mem_lat_iff_red h hv]
  constructor
  · intro H x hx y hy hr
    rcases H x hx y hy with h1 | h1
    · exact absurd hr h1
    · exact h1
  · intro H x hx y hy
    by_cases hr : h.red (x - y) = 0
    · exact Or.inr (H x hx y hy hr)
    · exact Or.inl hr

/-- Lattice tiling: `n` points pairwise distinct modulo a sublattice of index `n` form a complete
set of representatives, so every lattice point is `s + t` for exactly one `s ∈ P`, `t ∈ H`. -/
theorem tiles_of_distinct (P : List V) (hP : P.Nodup) (H : AddSubgroup V) (hd : DistinctMod P H)
    (hi : H.index = P.length) (hn : P.length ≠ 0) :
    ∀ x : V, ∃! s, s ∈ P ∧ x - s ∈ H := by
  classical
  intro x
  have : H.FiniteIndex := ⟨by omega⟩
  let F : Fin P.length → V ⧸ H := fun i => QuotientAddGroup.mk (P.get i)
  have hinj : Function.Injective F := by
    intro i j hij
    have : -(P.get i) + P.get j ∈ H := QuotientAddGroup.eq.1 hij
    have h2 : P.get j - P.get i ∈ H := by rwa [sub_eq_neg_add]
    have := hd _ (List.get_mem _ _) _ (List.get_mem _ _) h2
    exact ((List.Nodup.get_inj_iff hP).1 this).symm
  have hbij : Function.Bijective F := by
    apply hinj.bijective_of_nat_card_le
    rw [← AddSubgroup.index_eq_card, hi, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨i, hi'⟩ := hbij.2 (QuotientAddGroup.mk x)
  refine ⟨P.get i, ⟨List.get_mem _ _, ?_⟩, ?_⟩
  · have := QuotientAddGroup.eq.1 hi'
    convert this using 1; abel
  · rintro s ⟨hs, hxs⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hs
    have : P.get j - P.get i ∈ H := by
      have h1 := QuotientAddGroup.eq.1 hi'
      have := H.sub_mem h1 hxs
      convert this using 1; abel
    exact hd _ (List.get_mem _ _) _ (List.get_mem _ _) this

end Grp5
