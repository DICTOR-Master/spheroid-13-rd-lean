module

public import Grp5.HNF

@[expose] public section

/-!
# Integer matrices, the face-centred cubic lattice and the cube's symmetries

`mv M` is the integer matrix `M` acting on `ℤ³`. The face-centred cubic (FCC) lattice is the image
of the lattice coordinates under `fccMap` (basis `(1,1,0)`, `(1,0,1)`, `(0,1,1)`); it is exactly the
integer points with even coordinate sum (`mem_fcc_iff`) and has index 2 (`fcc_index`). Sublattices
of FCC of index `k` correspond to sublattices of `ℤ³` (lattice coordinates) of index `k`, with index
`2k` in `ℤ³` (`ncard_fcc_transfer`). The 48 symmetries of the cube are the signed permutation matrices
`signed48`; `toLat g` is `g` written in lattice coordinates (`toLat_spec`).
-/

namespace Grp5

open HNF

abbrev Mat := Fin 3 → Fin 3 → ℤ

/-- An integer matrix acting on `ℤ³`. -/
def mv (M : Mat) : V →+ V where
  toFun x := ![M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2, M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2,
    M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2]
  map_zero' := by refine vec3_ext ?_ ?_ ?_ <;> simp
  map_add' x y := by refine vec3_ext ?_ ?_ ?_ <;> simp <;> ring

theorem mv_apply (M : Mat) (x : V) : mv M x = ![M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2,
    M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2, M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2] := rfl

/-- Matrix product. -/
def mmul (A B : Mat) : Mat := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- The identity matrix. -/
def I3 : Mat := fun i j => if i = j then 1 else 0

theorem mv_mmul (A B : Mat) (x : V) : mv A (mv B x) = mv (mmul A B) x := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [mv_apply, mmul] <;> ring

theorem mv_I3 (x : V) : mv I3 x = x := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [mv_apply, I3]

/-- Determinant. -/
def det3 (M : Mat) : ℤ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-! ## Sublattices and matrices -/

theorem lat_le_iff (h : HNF) (K : AddSubgroup V) :
    h.lat ≤ K ↔ h.r1 ∈ K ∧ h.r2 ∈ K ∧ h.r3 ∈ K := by
  constructor
  · intro hle
    exact ⟨hle ⟨1, 0, 0, by simp⟩, hle ⟨0, 1, 0, by simp⟩, hle ⟨0, 0, 1, by simp⟩⟩
  · rintro ⟨h1, h2, h3⟩ x ⟨p, q, r, rfl⟩
    exact K.add_mem (K.add_mem (K.zsmul_mem h1 p) (K.zsmul_mem h2 q)) (K.zsmul_mem h3 r)

/-- The image of a sublattice under an invertible integer matrix, decided on the rows. -/
theorem map_lat_eq_iff (M N : Mat) (hMN : mmul M N = I3) (hNM : mmul N M = I3) (h g : HNF) :
    h.lat.map (mv M) = g.lat ↔
      (mv M h.r1 ∈ g.lat ∧ mv M h.r2 ∈ g.lat ∧ mv M h.r3 ∈ g.lat) ∧
      (mv N g.r1 ∈ h.lat ∧ mv N g.r2 ∈ h.lat ∧ mv N g.r3 ∈ h.lat) := by
  have back : ∀ y, mv N y ∈ h.lat ↔ y ∈ h.lat.map (mv M) := by
    intro y
    constructor
    · intro hy
      exact ⟨mv N y, hy, by rw [mv_mmul, hMN, mv_I3]⟩
    · rintro ⟨z, hz, rfl⟩
      rwa [mv_mmul, hNM, mv_I3]
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · have := (AddSubgroup.map_le_iff_le_comap.1 he.le)
      exact (lat_le_iff h _).1 this
    · rw [back, back, back, he]
      exact (lat_le_iff g _).1 le_rfl
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact AddSubgroup.map_le_iff_le_comap.2 ((lat_le_iff h _).2 h1)
    · rw [lat_le_iff]
      rw [back, back, back] at h2
      exact h2

/-! ## The face-centred cubic lattice -/

/-- Lattice coordinates to cube coordinates: basis `(1,1,0)`, `(1,0,1)`, `(0,1,1)`. -/
def Bfcc : Mat := !![1, 1, 0; 1, 0, 1; 0, 1, 1]

/-- Twice the inverse of `Bfcc`. -/
def Bfcc2inv : Mat := !![1, 1, -1; 1, -1, 1; -1, 1, 1]

def fccMap : V →+ V := mv Bfcc

theorem fccMap_apply (x : V) : fccMap x = ![x 0 + x 1, x 0 + x 2, x 1 + x 2] := by
  rw [fccMap, mv_apply]
  refine vec3_ext ?_ ?_ ?_ <;> simp [Bfcc]

theorem fccMap_injective : Function.Injective fccMap := by
  intro x y hxy
  have h0 := congrFun hxy 0
  have h1 := congrFun hxy 1
  have h2 := congrFun hxy 2
  simp [fccMap_apply] at h0 h1 h2
  refine vec3_ext ?_ ?_ ?_ <;> omega

/-- The FCC lattice. -/
def fcc : AddSubgroup V := fccMap.range

theorem mem_fcc_iff (y : V) : y ∈ fcc ↔ 2 ∣ y 0 + y 1 + y 2 := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [fccMap_apply]
    exact ⟨x 0 + x 1 + x 2, by ring⟩
  · rintro ⟨m, hm⟩
    refine ⟨![m - y 2, m - y 1, m - y 0], ?_⟩
    rw [fccMap_apply]
    refine vec3_ext ?_ ?_ ?_ <;> simp <;> omega

/-- FCC in Hermite normal form: rows `(1,0,1)`, `(0,1,1)`, `(0,0,2)`. -/
def hnfFcc : HNF := ⟨1, 0, 1, 1, 1, 2⟩

theorem fcc_eq_lat : fcc = hnfFcc.lat := by
  ext y
  rw [mem_fcc_iff, mem_lat_iff_red _ (by decide)]
  constructor
  · intro hy
    refine vec3_ext ?_ ?_ ?_ <;> simp [red0, red1, red2, hnfFcc] <;> omega
  · intro hy
    have := congrFun hy 2
    simp [red2, hnfFcc] at this
    omega

theorem fcc_index : fcc.index = 2 := by
  rw [fcc_eq_lat, index_lat _ (by decide)]
  rfl

theorem index_map_fcc (H : AddSubgroup V) : (H.map fccMap).index = 2 * H.index := by
  rw [AddSubgroup.index_map_of_injective H fccMap_injective]
  change H.index * fcc.index = _
  rw [fcc_index, mul_comm]

theorem distinct_map_fcc (P : List V) (H : AddSubgroup V) :
    DistinctMod (P.map fccMap) (H.map fccMap) ↔ DistinctMod P H := by
  simp only [DistinctMod, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro hd x hx y hy hxy
    have := hd _ x hx rfl _ y hy rfl (by
      rw [← map_sub]; exact (AddSubgroup.mem_map_iff_mem fccMap_injective).2 hxy)
    exact fccMap_injective this
  · rintro hd _ x hx rfl _ y hy rfl hxy
    rw [← map_sub, AddSubgroup.mem_map_iff_mem fccMap_injective] at hxy
    rw [hd x hx y hy hxy]

/-- Sublattices of FCC of index `2k` in `ℤ³` are the images of the sublattices of index `k` in
lattice coordinates. -/
theorem ncard_fcc_transfer (k : ℕ) (Q : AddSubgroup V → Prop) :
    {L : AddSubgroup V | L ≤ fcc ∧ L.index = 2 * k ∧ Q L}.ncard =
      {H : AddSubgroup V | H.index = k ∧ Q (H.map fccMap)}.ncard := by
  have hset : {L : AddSubgroup V | L ≤ fcc ∧ L.index = 2 * k ∧ Q L} =
      (fun H => H.map fccMap) '' {H : AddSubgroup V | H.index = k ∧ Q (H.map fccMap)} := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hle, hi, hq⟩
      have hL : (L.comap fccMap).map fccMap = L := AddSubgroup.map_comap_eq_self hle
      refine ⟨L.comap fccMap, ⟨?_, by rw [hL]; exact hq⟩, hL⟩
      have := index_map_fcc (L.comap fccMap)
      rw [hL, hi] at this
      omega
    · rintro ⟨H, ⟨hi, hq⟩, rfl⟩
      exact ⟨AddSubgroup.map_le_range _ _, by rw [index_map_fcc, hi], hq⟩
  rw [hset, Set.ncard_image_of_injective _ (AddSubgroup.map_injective fccMap_injective)]

/-! ## The 48 symmetries of the cube -/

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

/-- The transpose (the inverse of an orthogonal matrix). -/
def tr3 (M : Mat) : Mat := fun i j => M j i

/-- A cube symmetry written in lattice coordinates: `Bfcc⁻¹ g Bfcc` (exact division by 2). -/
def toLat (g : Mat) : Mat := fun i j => mmul (mmul Bfcc2inv g) Bfcc i j / 2

theorem signed48_length : signed48.length = 48 := by decide
theorem rot24_length : rot24.length = 24 := by decide

/-- Each symmetry is orthogonal, and in lattice coordinates it is an integer matrix with
`Bfcc · toLat g = g · Bfcc`, with inverse `toLat gᵀ`. -/
theorem toLat_spec : ∀ g ∈ signed48, mmul g (tr3 g) = I3 ∧ mmul Bfcc (toLat g) = mmul g Bfcc ∧
    mmul (toLat g) (toLat (tr3 g)) = I3 ∧ mmul (toLat (tr3 g)) (toLat g) = I3 := by
  decide

theorem fccMap_toLat (g : Mat) (hg : g ∈ signed48) (x : V) :
    fccMap (mv (toLat g) x) = mv g (fccMap x) := by
  unfold fccMap
  rw [mv_mmul, mv_mmul, (toLat_spec g hg).2.1]

theorem orth_spec : ∀ g ∈ signed48, mmul (tr3 g) g = I3 := by decide

/-- The pyritohedral group (the symmetries of the Jewel's cell pattern): signed cyclic permutations. -/
def th24 : List Mat :=
  [((0 : Fin 3), (1 : Fin 3), (2 : Fin 3)), (1, 2, 0), (2, 0, 1)].flatMap fun p => [1, -1].flatMap
    fun s0 => [1, -1].flatMap fun s1 => [1, -1].map fun s2 => spMat p.1 p.2.1 p.2.2 s0 s1 s2

theorem th24_sub : ∀ g ∈ th24, g ∈ signed48 := by decide
theorem th24_length : th24.length = 24 := by decide

/-- Row test for the image of a sublattice under an invertible matrix `M` with inverse `N`. -/
def mapsToM (M N : Mat) (h h' : HNF) : Bool :=
  (h'.red (mv M h.r1) == 0) && (h'.red (mv M h.r2) == 0) && (h'.red (mv M h.r3) == 0) &&
  (h.red (mv N h'.r1) == 0) && (h.red (mv N h'.r2) == 0) && (h.red (mv N h'.r3) == 0)

theorem mapsToM_iff (M N : Mat) (hMN : mmul M N = I3) (hNM : mmul N M = I3) (h h' : HNF)
    (hv : h.Valid) (hv' : h'.Valid) : mapsToM M N h h' = true ↔ h.lat.map (mv M) = h'.lat := by
  rw [map_lat_eq_iff _ _ hMN hNM, mem_lat_iff_red _ hv', mem_lat_iff_red _ hv',
    mem_lat_iff_red _ hv', mem_lat_iff_red _ hv, mem_lat_iff_red _ hv, mem_lat_iff_red _ hv]
  simp only [mapsToM, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- For a cube symmetry acting in cube coordinates. -/
theorem mapsToM_sym_iff (g : Mat) (hg : g ∈ signed48) (h h' : HNF) (hv : h.Valid) (hv' : h'.Valid) :
    mapsToM g (tr3 g) h h' = true ↔ h.lat.map (mv g) = h'.lat :=
  mapsToM_iff g (tr3 g) (toLat_spec g hg).1 (orth_spec g hg) h h' hv hv'

/-! ## Tilings of the FCC lattice -/

/-- Cube coordinates back to lattice coordinates (on FCC). -/
def fccInv (y : V) : V := ![(y 0 + y 1 - y 2) / 2, (y 0 - y 1 + y 2) / 2, (-y 0 + y 1 + y 2) / 2]

theorem fccMap_fccInv (y : V) (hy : y ∈ fcc) : fccMap (fccInv y) = y := by
  rw [mem_fcc_iff] at hy
  rw [fccMap_apply]
  refine vec3_ext ?_ ?_ ?_ <;> simp [fccInv] <;> omega

/-- Boolean test that the span of a Hermite normal form lies in FCC. -/
def fccB (h : HNF) : Bool := ((h.a + h.b + h.c) % 2 == 0) && ((h.d + h.e) % 2 == 0) && (h.f % 2 == 0)

theorem lat_le_fcc_iff (h : HNF) : h.lat ≤ fcc ↔ fccB h = true := by
  rw [lat_le_iff, mem_fcc_iff, mem_fcc_iff, mem_fcc_iff]
  simp only [r1, r2, r3, fccB, Bool.and_eq_true, beq_iff_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  omega

/-- A set of `n` points of FCC, distinct modulo a sublattice `L ≤ FCC` of index `2n` in `ℤ³`, tiles
FCC: every FCC point is a point of the set plus a translation in `L`, in exactly one way. -/
theorem tiles_fcc (P : List V) (hP : P.Nodup) (hPf : ∀ p ∈ P, p ∈ fcc) (L : AddSubgroup V)
    (hL : L ≤ fcc) (hd : DistinctMod P L) (hi : L.index = 2 * P.length) (hn : P.length ≠ 0) :
    ∀ x ∈ fcc, ∃! s, s ∈ P ∧ x - s ∈ L := by
  intro x hx
  set H := L.comap fccMap
  have hHL : H.map fccMap = L := AddSubgroup.map_comap_eq_self hL
  set P' := P.map fccInv
  have hPP : P'.map fccMap = P := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id P]
    exact List.map_congr_left (fun p hp => fccMap_fccInv p (hPf p hp))
  have hd' : DistinctMod P' H := by
    rw [← distinct_map_fcc, hPP, hHL]; exact hd
  have hnd' : P'.Nodup := by
    apply List.Nodup.of_map fccMap; rw [hPP]; exact hP
  have hi' : H.index = P'.length := by
    have := index_map_fcc H
    rw [hHL, hi] at this
    simp only [P', List.length_map]; omega
  obtain ⟨s', ⟨hs', hxs'⟩, huniq⟩ := tiles_of_distinct P' hnd' H hd' hi' (by simpa [P'] using hn)
    (fccInv x)
  refine ⟨fccMap s', ⟨?_, ?_⟩, ?_⟩
  · rw [← hPP]; exact List.mem_map_of_mem hs'
  · have : fccMap (fccInv x - s') ∈ L := hxs'
    rwa [map_sub, fccMap_fccInv x hx] at this
  · rintro s ⟨hs, hxs⟩
    rw [← hPP] at hs
    obtain ⟨s'', hs'', rfl⟩ := List.mem_map.1 hs
    have : fccInv x - s'' ∈ H := by
      show fccMap (fccInv x - s'') ∈ L
      rwa [map_sub, fccMap_fccInv x hx]
    rw [huniq s'' ⟨hs'', this⟩]

end Grp5
