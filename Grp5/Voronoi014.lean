module

public import Grp5.Spheroid13b

@[expose] public section

/-!
# Record 014 (DICTO Spheroid-13 RD, §2): the Voronoi cell of the block lattice has 14 faces

The block lattice in cube coordinates is `blk`, the image of the paper's lattice `L13` under `fccMap`: the integer
points with even coordinate sum and `y₁ + 9y₂ + 3y₃ ≡ 0 (mod 13)` (`mem_blk_iff`). Its Voronoi cell `vor` is the set of
points of space at least as near to `0` as to every lattice point. Proved:

* `vor_eq`: the cell is cut out by the 14 planes `2 x · v ≤ |v|²` of the vectors `RV k`, the 6 + 2 + 6 shortest lattice
  vectors (squared lengths 10, 12, 14; `RV_lengths`, `RV_short`);
* `facets_eq`, `facets_card`: the facet vectors of the cell (lattice vectors `v ≠ 0` with a point of the cell on the
  plane of `v` and strictly inside the planes of all other nonzero lattice vectors) are exactly the 14, so **the
  Voronoi cell has exactly 14 faces**.

Method: for a point of the 14-plane solid every coordinate is at most `25/13` in size (exact certificates `bndCerts`);
a lattice vector with a coordinate of size at least 6 is then never reached; each lattice vector in the box
`[−5, 5]³` is a nonnegative combination of three of the 14 with the right bound (exact certificates `boxCerts`, found
at a corner of the cell where the three planes meet: a Farkas argument). The midpoint `v/2` of each of the 14 lies in
the cell and on no other plane (finite check in `[−3, 3]³`).

With Claude (Anthropic).
-/

namespace Grp5.Voronoi014

open Grp5 HNF Spheroid13b

/-- The block lattice in cube coordinates. -/
def blk : AddSubgroup V := L13.map fccMap

/-- The test for `blk`. -/
def inBlkB (y : V) : Bool := decide ((2 : ℤ) ∣ y 0 + y 1 + y 2) && decide ((13 : ℤ) ∣ y 0 + 9 * y 1 + 3 * y 2)

theorem mem_blk_iff (y : V) : y ∈ blk ↔ (2 : ℤ) ∣ y 0 + y 1 + y 2 ∧ (13 : ℤ) ∣ y 0 + 9 * y 1 + 3 * y 2 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_L13] at hx
    simp only [fccMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    omega
  · rintro ⟨h2, h13⟩
    have hf : y ∈ fcc := (mem_fcc_iff y).2 h2
    refine ⟨fccInv y, ?_, fccMap_fccInv y hf⟩
    rw [SetLike.mem_coe, mem_L13]
    simp only [fccInv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    omega

theorem inBlkB_iff (y : V) : inBlkB y = true ↔ y ∈ blk := by
  rw [mem_blk_iff]; simp [inBlkB]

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

lemma sqd_eq (x : Fin 3 → ℝ) (y : V) : sqd x y = sqr x - 2 * rdz x y + (nsq y : ℝ) := by
  simp only [sqd, sqr, rdz, nsq]; push_cast; ring

lemma le_iff (x : Fin 3 → ℝ) (y : V) : sqr x ≤ sqd x y ↔ 2 * rdz x y ≤ (nsq y : ℝ) := by
  rw [sqd_eq]; constructor <;> intro h <;> linarith

lemma lt_iff (x : Fin 3 → ℝ) (y : V) : sqr x < sqd x y ↔ 2 * rdz x y < (nsq y : ℝ) := by
  rw [sqd_eq]; constructor <;> intro h <;> linarith

lemma eq_iff (x : Fin 3 → ℝ) (y : V) : sqr x = sqd x y ↔ 2 * rdz x y = (nsq y : ℝ) := by
  rw [sqd_eq]; constructor <;> intro h <;> linarith

/-- The 14 shortest lattice vectors in cube coordinates (`fccMap` of `short14`). -/
def RV : Fin 14 → V := ![![-3, 0, 1], ![0, -1, 3], ![1, -3, 0], ![-1, 3, 0], ![0, 1, -3], ![3, 0, -1], ![-2, -2, -2],
  ![2, 2, 2], ![-2, -3, 1], ![-1, 2, 3], ![-3, 1, -2], ![3, -1, 2], ![1, -2, -3], ![2, 3, -1]]

theorem RV_short : List.ofFn RV = short14.map fccMap := by
  simp only [short14, List.map_cons, List.map_nil, fccMap_apply]; decide

theorem RV_lengths : List.ofFn (fun k => nsq (RV k)) = [10, 10, 10, 10, 10, 10, 12, 12, 14, 14, 14, 14, 14, 14] := by
  decide

theorem RV_mem : ∀ k, inBlkB (RV k) = true := by decide

theorem RV_ne_zero : ∀ k, RV k ≠ 0 := by decide

theorem RV_inj : Function.Injective RV := by
  intro i j h; revert i j; decide

/-- The solid of the 14 planes. -/
def vorP : Set (Fin 3 → ℝ) := {x | ∀ k, 2 * rdz x (RV k) ≤ (nsq (RV k) : ℝ)}

/-- A certificate: target `t`, bound `b`, three of the 14, their coefficients, a denominator `d`. -/
abbrev Cert := V × ℤ × (Fin 14 × Fin 14 × Fin 14) × (ℕ × ℕ × ℕ) × ℕ

/-- `d t = cᵢ Rᵢ + cⱼ Rⱼ + cₖ Rₖ` and `cᵢ |Rᵢ|² + cⱼ |Rⱼ|² + cₖ |Rₖ|² ≤ d b`, `d > 0`. -/
def checkCert (e : Cert) : Bool :=
  decide (0 < e.2.2.2.2) && (List.finRange 3).all (fun m =>
    decide ((e.2.2.2.2 : ℤ) * e.1 m = e.2.2.2.1.1 * RV e.2.2.1.1 m + e.2.2.2.1.2.1 * RV e.2.2.1.2.1 m +
      e.2.2.2.1.2.2 * RV e.2.2.1.2.2 m)) &&
    decide ((e.2.2.2.1.1 : ℤ) * nsq (RV e.2.2.1.1) + e.2.2.2.1.2.1 * nsq (RV e.2.2.1.2.1) +
      e.2.2.2.1.2.2 * nsq (RV e.2.2.1.2.2) ≤ e.2.2.2.2 * e.2.1)

lemma rdz_comb {x : Fin 3 → ℝ} {t : V} {i j k : Fin 14} {ci cj ck d : ℕ}
    (he : ∀ m, (d : ℤ) * t m = ci * RV i m + cj * RV j m + ck * RV k m) :
    (d : ℝ) * rdz x t = ci * rdz x (RV i) + cj * rdz x (RV j) + ck * rdz x (RV k) := by
  have h0 : (d : ℝ) * t 0 = ci * RV i 0 + cj * RV j 0 + ck * RV k 0 := by exact_mod_cast he 0
  have h1 : (d : ℝ) * t 1 = ci * RV i 1 + cj * RV j 1 + ck * RV k 1 := by exact_mod_cast he 1
  have h2 : (d : ℝ) * t 2 = ci * RV i 2 + cj * RV j 2 + ck * RV k 2 := by exact_mod_cast he 2
  simp only [rdz]
  linear_combination x 0 * h0 + x 1 * h1 + x 2 * h2

lemma checkCert_spec {t : V} {b : ℤ} {i j k : Fin 14} {ci cj ck d : ℕ}
    (h : checkCert (t, b, (i, j, k), (ci, cj, ck), d) = true) :
    0 < d ∧ (∀ m, (d : ℤ) * t m = ci * RV i m + cj * RV j m + ck * RV k m) ∧
      (ci : ℤ) * nsq (RV i) + cj * nsq (RV j) + ck * nsq (RV k) ≤ d * b := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Soundness of a certificate** on the 14-plane solid. -/
theorem cert_sound {x : Fin 3 → ℝ} (hx : x ∈ vorP) {e : Cert} (h : checkCert e = true) :
    2 * rdz x e.1 ≤ (e.2.1 : ℝ) := by
  obtain ⟨t, b, ⟨i, j, k⟩, ⟨ci, cj, ck⟩, d⟩ := e
  obtain ⟨hd, he, hb⟩ := checkCert_spec h
  have hc := rdz_comb (x := x) he
  have hb' : (ci : ℝ) * nsq (RV i) + cj * nsq (RV j) + ck * nsq (RV k) ≤ d * b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 := mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg (α := ℝ) ci)
  have e2 := mul_le_mul_of_nonneg_left (hx j) (Nat.cast_nonneg (α := ℝ) cj)
  have e3 := mul_le_mul_of_nonneg_left (hx k) (Nat.cast_nonneg (α := ℝ) ck)
  have : (d : ℝ) * (2 * rdz x t) ≤ d * b := by nlinarith
  exact le_of_mul_le_mul_left this hd'

/-- **Tightness.** If the certificate's bound is attained, each plane with a positive coefficient is attained. -/
theorem cert_tight {x : Fin 3 → ℝ} (hx : x ∈ vorP) {t : V} {b : ℤ} {i j k : Fin 14} {ci cj ck d : ℕ}
    (h : checkCert (t, b, (i, j, k), (ci, cj, ck), d) = true) (heq : 2 * rdz x t = (b : ℝ)) :
    (0 < ci → 2 * rdz x (RV i) = nsq (RV i)) ∧ (0 < cj → 2 * rdz x (RV j) = nsq (RV j)) ∧
    (0 < ck → 2 * rdz x (RV k) = nsq (RV k)) := by
  obtain ⟨hd, he, hb⟩ := checkCert_spec h
  have hc := rdz_comb (x := x) he
  have hb' : (ci : ℝ) * nsq (RV i) + cj * nsq (RV j) + ck * nsq (RV k) ≤ d * b := by exact_mod_cast hb
  have s1 := hx i
  have s2 := hx j
  have s3 := hx k
  have p1 : (0 : ℝ) ≤ ci := Nat.cast_nonneg ci
  have p2 : (0 : ℝ) ≤ cj := Nat.cast_nonneg cj
  have p3 : (0 : ℝ) ≤ ck := Nat.cast_nonneg ck
  have tot : (ci : ℝ) * (nsq (RV i) - 2 * rdz x (RV i)) + cj * (nsq (RV j) - 2 * rdz x (RV j)) +
      ck * (nsq (RV k) - 2 * rdz x (RV k)) ≤ 0 := by nlinarith
  have q1 : (0 : ℝ) ≤ ci * (nsq (RV i) - 2 * rdz x (RV i)) := mul_nonneg p1 (by linarith)
  have q2 : (0 : ℝ) ≤ cj * (nsq (RV j) - 2 * rdz x (RV j)) := mul_nonneg p2 (by linarith)
  have q3 : (0 : ℝ) ≤ ck * (nsq (RV k) - 2 * rdz x (RV k)) := mul_nonneg p3 (by linarith)
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · have hp' : (0 : ℝ) < ci := by exact_mod_cast hp
    have h0 : (ci : ℝ) * (nsq (RV i) - 2 * rdz x (RV i)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith
  · have hp' : (0 : ℝ) < cj := by exact_mod_cast hp
    have h0 : (cj : ℝ) * (nsq (RV j) - 2 * rdz x (RV j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith
  · have hp' : (0 : ℝ) < ck := by exact_mod_cast hp
    have h0 : (ck : ℝ) * (nsq (RV k) - 2 * rdz x (RV k)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith

def bndCerts : List Cert := [(![13, 0, 0], 50, (5, 7, 11), (6, 1, 2), 2),
  (![-13, 0, 0], 50, (0, 6, 10), (6, 1, 2), 2), (![0, 13, 0], 50, (3, 7, 13), (6, 1, 2), 2),
  (![0, -13, 0], 50, (2, 6, 8), (6, 1, 2), 2), (![0, 0, 13], 50, (1, 7, 9), (6, 1, 2), 2),
  (![0, 0, -13], 50, (4, 6, 12), (6, 1, 2), 2)]

def boxCerts : List Cert := [(![-5, -4, 5], 66, (0, 1, 8), (1, 1, 1), 1),
  (![-5, -3, 2], 38, (0, 1, 8), (1, 0, 1), 1), (![-5, -2, -1], 30, (0, 6, 8), (1, 1, 0), 1),
  (![-5, -1, -4], 42, (4, 6, 10), (0, 1, 1), 1), (![-5, 5, 4], 66, (0, 3, 9), (1, 1, 1), 1),
  (![-4, -5, -1], 42, (0, 6, 8), (0, 1, 1), 1), (![-4, -4, -4], 48, (0, 6, 8), (0, 2, 0), 1),
  (![-4, 2, 4], 36, (0, 3, 9), (1, 0, 1), 1), (![-4, 3, 1], 26, (0, 3, 9), (1, 1, 0), 1),
  (![-4, 4, -2], 36, (0, 3, 10), (0, 1, 1), 1), (![-4, 5, -5], 66, (3, 4, 10), (1, 1, 1), 1),
  (![-3, -1, 4], 26, (0, 1, 8), (1, 1, 0), 1), (![-3, 0, 1], 10, (0, 1, 8), (1, 0, 0), 1),
  (![-3, 1, -2], 14, (4, 6, 10), (0, 0, 1), 1), (![-3, 2, -5], 38, (4, 6, 10), (1, 0, 1), 1),
  (![-2, -4, 4], 36, (0, 1, 8), (0, 1, 1), 1), (![-2, -3, 1], 14, (0, 1, 8), (0, 0, 1), 1),
  (![-2, -2, -2], 12, (0, 6, 8), (0, 1, 0), 1), (![-2, -1, -5], 30, (4, 6, 10), (1, 1, 0), 1),
  (![-2, 5, 3], 38, (0, 3, 9), (0, 1, 1), 1), (![-1, -5, -2], 30, (2, 6, 8), (1, 1, 0), 1),
  (![-1, -4, -5], 42, (4, 6, 12), (0, 1, 1), 1), (![-1, 2, 3], 14, (0, 3, 9), (0, 0, 1), 1),
  (![-1, 3, 0], 10, (3, 4, 13), (1, 0, 0), 1), (![-1, 4, -3], 26, (3, 4, 13), (1, 1, 0), 1),
  (![0, -1, 3], 10, (0, 1, 8), (0, 1, 0), 1), (![0, 1, -3], 10, (3, 4, 13), (0, 1, 0), 1),
  (![1, -4, 3], 26, (1, 2, 8), (1, 1, 0), 1), (![1, -3, 0], 10, (2, 5, 11), (1, 0, 0), 1),
  (![1, -2, -3], 14, (4, 5, 12), (0, 0, 1), 1), (![1, 4, 5], 42, (3, 7, 9), (0, 1, 1), 1),
  (![1, 5, 2], 30, (3, 7, 9), (1, 1, 0), 1), (![2, -5, -3], 38, (2, 5, 12), (1, 0, 1), 1),
  (![2, 1, 5], 30, (1, 7, 11), (1, 1, 0), 1), (![2, 2, 2], 12, (3, 7, 9), (0, 1, 0), 1),
  (![2, 3, -1], 14, (3, 4, 13), (0, 0, 1), 1), (![2, 4, -4], 36, (3, 4, 13), (0, 1, 1), 1),
  (![3, -2, 5], 38, (1, 7, 11), (1, 0, 1), 1), (![3, -1, 2], 14, (2, 5, 11), (0, 0, 1), 1),
  (![3, 0, -1], 10, (4, 5, 12), (0, 1, 0), 1), (![3, 1, -4], 26, (4, 5, 12), (1, 1, 0), 1),
  (![4, -5, 5], 66, (1, 2, 11), (1, 1, 1), 1), (![4, -4, 2], 36, (2, 5, 11), (1, 0, 1), 1),
  (![4, -3, -1], 26, (2, 5, 11), (1, 1, 0), 1), (![4, -2, -4], 36, (4, 5, 12), (0, 1, 1), 1),
  (![4, 4, 4], 48, (3, 7, 9), (0, 2, 0), 1), (![4, 5, 1], 42, (3, 7, 13), (0, 1, 1), 1),
  (![5, -5, -4], 66, (2, 5, 12), (1, 1, 1), 1), (![5, 1, 4], 42, (1, 7, 11), (0, 1, 1), 1),
  (![5, 2, 1], 30, (5, 7, 13), (1, 1, 0), 1), (![5, 3, -2], 38, (5, 7, 13), (1, 0, 1), 1),
  (![5, 4, -5], 66, (4, 5, 13), (1, 1, 1), 1)]


theorem bnd_ok : ∀ e ∈ bndCerts, checkCert e = true := by decide

/-- Every point of the 14-plane solid has coordinates of size at most `25/13`. -/
theorem coord_bound {x : Fin 3 → ℝ} (hx : x ∈ vorP) : ∀ m : Fin 3, |x m| ≤ 25 / 13 := by
  have hc : ∀ e ∈ bndCerts, 2 * rdz x e.1 ≤ (e.2.1 : ℝ) := fun e he => cert_sound hx (bnd_ok e he)
  simp only [bndCerts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc
  simp [rdz] at c0 c1 c2 c3 c4 c5
  intro m
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [abs_le] <;> constructor <;> linarith

lemma sq_part (a : ℝ) (n : ℝ) (ha : |a| ≤ 25 / 13) : -(25 / 13) ^ 2 ≤ n ^ 2 - 2 * a * n := by
  rw [abs_le] at ha; nlinarith [sq_nonneg (n - a)]

lemma big_part (a : ℝ) (n : ℝ) (ha : |a| ≤ 25 / 13) (hn : 6 ≤ |n|) : 168 / 13 ≤ n ^ 2 - 2 * a * n := by
  rw [abs_le] at ha
  rcases le_abs'.1 hn with h | h <;> nlinarith

/-- **Far lattice vectors are never reached**: a vector with a coordinate of size at least 6 bounds no point of the
14-plane solid. -/
theorem tail {x : Fin 3 → ℝ} (hx : x ∈ vorP) (y : V) (hy : 6 ≤ |y 0| ∨ 6 ≤ |y 1| ∨ 6 ≤ |y 2|) :
    2 * rdz x y < (nsq y : ℝ) := by
  have hb := coord_bound hx
  have e : (nsq y : ℝ) - 2 * rdz x y = ((y 0 : ℝ) ^ 2 - 2 * x 0 * y 0) + ((y 1 : ℝ) ^ 2 - 2 * x 1 * y 1) +
      ((y 2 : ℝ) ^ 2 - 2 * x 2 * y 2) := by simp only [nsq, rdz]; push_cast; ring
  have s0 := sq_part (x 0) (y 0) (hb 0)
  have s1 := sq_part (x 1) (y 1) (hb 1)
  have s2 := sq_part (x 2) (y 2) (hb 2)
  have cast6 : ∀ m, 6 ≤ |y m| → (6 : ℝ) ≤ |(y m : ℝ)| := fun m h => by
    rw [← Int.cast_abs]; exact_mod_cast h
  rcases hy with h | h | h
  · have := big_part (x 0) (y 0) (hb 0) (cast6 0 h); nlinarith
  · have := big_part (x 1) (y 1) (hb 1) (cast6 1 h); nlinarith
  · have := big_part (x 2) (y 2) (hb 2) (cast6 2 h); nlinarith

theorem box_ok : ∀ a ∈ Finset.Icc (-5 : ℤ) 5, ∀ b ∈ Finset.Icc (-5 : ℤ) 5, ∀ c ∈ Finset.Icc (-5 : ℤ) 5,
    inBlkB ![a, b, c] = true → ![a, b, c] ≠ 0 →
    ∃ e ∈ boxCerts, e.1 = ![a, b, c] ∧ e.2.1 = nsq ![a, b, c] ∧ checkCert e = true ∧
      (0 < e.2.2.2.1.1 ∨ 0 < e.2.2.2.1.2.1 ∨ 0 < e.2.2.2.1.2.2) := by
  decide +kernel

lemma vec_eta (y : V) : y = ![y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

/-- For a lattice vector in the box `[−5, 5]³`, its certificate. -/
theorem box_cert (y : V) (hy : y ∈ blk) (h0 : y ≠ 0) (hb : |y 0| ≤ 5 ∧ |y 1| ≤ 5 ∧ |y 2| ≤ 5) :
    ∃ e ∈ boxCerts, e.1 = y ∧ e.2.1 = nsq y ∧ checkCert e = true ∧
      (0 < e.2.2.2.1.1 ∨ 0 < e.2.2.2.1.2.1 ∨ 0 < e.2.2.2.1.2.2) := by
  rw [← inBlkB_iff, vec_eta y] at hy
  rw [vec_eta y] at h0 ⊢
  obtain ⟨b0, b1, b2⟩ := hb
  rw [abs_le] at b0 b1 b2
  exact box_ok _ (Finset.mem_Icc.2 b0) _ (Finset.mem_Icc.2 b1) _ (Finset.mem_Icc.2 b2) hy h0

lemma box_or_tail (y : V) : (|y 0| ≤ 5 ∧ |y 1| ≤ 5 ∧ |y 2| ≤ 5) ∨ (6 ≤ |y 0| ∨ 6 ≤ |y 1| ∨ 6 ≤ |y 2|) := by
  omega

/-- The 14-plane solid satisfies the plane of every lattice vector. -/
theorem vorP_plane {x : Fin 3 → ℝ} (hx : x ∈ vorP) (y : V) (hy : y ∈ blk) : 2 * rdz x y ≤ (nsq y : ℝ) := by
  by_cases h0 : y = 0
  · subst h0; simp [rdz, nsq]
  rcases box_or_tail y with hb | ht
  · obtain ⟨e, -, h1, h2, hc, -⟩ := box_cert y hy h0 hb
    have := cert_sound hx hc
    rw [h1, h2] at this; exact this
  · exact (tail hx y ht).le

/-- **The Voronoi cell is the solid of the 14 planes** of the shortest lattice vectors. -/
theorem vor_eq : vor = vorP := by
  ext x
  constructor
  · intro hx k
    exact (le_iff x _).1 (hx _ ((inBlkB_iff _).1 (RV_mem k)))
  · intro hx y hy
    exact (le_iff x y).2 (vorP_plane hx y hy)

/-- The facet vectors of the cell: nonzero lattice vectors `v` with a point of the cell on the plane of `v` that lies
strictly inside the planes of all other nonzero lattice vectors. -/
def facetVec : Set V :=
  {v | v ∈ blk ∧ v ≠ 0 ∧ ∃ x ∈ vor, sqr x = sqd x v ∧ ∀ w ∈ blk, w ≠ 0 → w ≠ v → sqr x < sqd x w}

def dotZ (v w : V) : ℤ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

theorem mid_in : ∀ k j, dotZ (RV k) (RV j) ≤ nsq (RV j) := by decide

theorem near_check : ∀ a ∈ Finset.Icc (-3 : ℤ) 3, ∀ b ∈ Finset.Icc (-3 : ℤ) 3, ∀ c ∈ Finset.Icc (-3 : ℤ) 3,
    inBlkB ![a, b, c] = true → ![a, b, c] ≠ 0 → ∀ k, ![a, b, c] ≠ RV k → nsq ![a, b, c] ≤ nsq (RV k) →
      dotZ (RV k) ![a, b, c] < nsq ![a, b, c] := by
  decide +kernel

theorem RV_le14 : ∀ k, nsq (RV k) ≤ 14 := by decide

lemma rdz_half (k : Fin 14) (w : V) :
    2 * rdz (fun m => (1 / 2 : ℝ) * (RV k m : ℝ)) w = (dotZ (RV k) w : ℝ) := by
  simp only [rdz, dotZ]; push_cast; ring

/-- The midpoint of `RV k` lies strictly inside the plane of every other nonzero lattice vector. -/
theorem mid_strict (k : Fin 14) (w : V) (hw : w ∈ blk) (h0 : w ≠ 0) (hne : w ≠ RV k) :
    dotZ (RV k) w < nsq w := by
  by_cases hn : nsq (RV k) < nsq w
  · have : 2 * dotZ (RV k) w ≤ nsq (RV k) + nsq w := by
      simp only [dotZ, nsq]
      nlinarith [sq_nonneg (RV k 0 - w 0), sq_nonneg (RV k 1 - w 1), sq_nonneg (RV k 2 - w 2)]
    omega
  · have hn' : nsq w ≤ nsq (RV k) := le_of_not_gt hn
    have h14 := RV_le14 k
    have hb : |w 0| ≤ 3 ∧ |w 1| ≤ 3 ∧ |w 2| ≤ 3 := by
      have hw14 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 14 := by simp only [nsq] at hn' h14; omega
      refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    rw [← inBlkB_iff, vec_eta w] at hw
    rw [vec_eta w] at h0 hne hn' ⊢
    obtain ⟨b0, b1, b2⟩ := hb
    rw [abs_le] at b0 b1 b2
    exact near_check _ (Finset.mem_Icc.2 b0) _ (Finset.mem_Icc.2 b1) _ (Finset.mem_Icc.2 b2) hw h0 k hne hn'

/-- **The facet vectors are exactly the 14 shortest lattice vectors.** -/
theorem facets_eq : facetVec = Set.range RV := by
  ext v
  constructor
  · rintro ⟨hv, h0, x, hx, heq, hstr⟩
    rw [vor_eq] at hx
    rw [eq_iff] at heq
    by_contra hnot
    have hne : ∀ k, RV k ≠ v := fun k h => hnot ⟨k, h⟩
    have contra : ∀ k, 2 * rdz x (RV k) = nsq (RV k) → False := fun k hk =>
      absurd ((lt_iff x _).1 (hstr _ ((inBlkB_iff _).1 (RV_mem k)) (RV_ne_zero k) (hne k))) (by linarith)
    rcases box_or_tail v with hb | ht
    · obtain ⟨⟨t, b, ⟨i, j, k⟩, ⟨ci, cj, ck⟩, d⟩, -, h1, h2, hc, hpos⟩ := box_cert v hv h0 hb
      simp only at h1 h2 hpos
      subst h1 h2
      obtain ⟨t1, t2, t3⟩ := cert_tight hx hc heq
      rcases hpos with p | p | p
      · exact contra _ (t1 p)
      · exact contra _ (t2 p)
      · exact contra _ (t3 p)
    · have := tail hx v ht; linarith
  · rintro ⟨k, rfl⟩
    refine ⟨(inBlkB_iff _).1 (RV_mem k), RV_ne_zero k, fun m => (1 / 2 : ℝ) * (RV k m : ℝ), ?_, ?_, ?_⟩
    · rw [vor_eq]; intro j
      rw [rdz_half]; exact_mod_cast mid_in k j
    · rw [eq_iff, rdz_half]; simp only [dotZ, nsq]; push_cast; ring
    · intro w hw h0 hne
      rw [lt_iff, rdz_half]; exact_mod_cast mid_strict k w hw h0 hne

/-- **The Voronoi cell of the block lattice has exactly 14 faces.** -/
theorem facets_card : facetVec.ncard = 14 := by
  rw [facets_eq, ← Set.image_univ, Set.ncard_image_of_injective _ RV_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Grp5.Voronoi014
