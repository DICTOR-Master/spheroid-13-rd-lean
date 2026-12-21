module

public import Grp5.Lattice

@[expose] public section

/-!
# Record 014 (DICTO Spheroid-13 RD, §1, §7): the block of thirteen fills space by translation

The FCC lattice in lattice coordinates is `ℤ³` (`Lattice.lean`). The block is a cell and its twelve
face neighbours, `S13`. Results:

* `index13_count`: there are exactly 183 sublattices of index 13 (Hermite normal forms, all of them).
* `good13_count`: exactly 8 of them have the thirteen points pairwise distinct modulo the sublattice;
  `good13_iff` lists them; `block13_tiles`: for each of them every lattice point is uniquely a block
  point plus a translation (the lattice tiling). The same counts hold in cube coordinates for the
  sublattices of FCC of index 26 in `ℤ³` (`good13_count_cube`).
* `good8_rot_transitive`: the 24 turns of the cube carry any of the 8 to any other (one arrangement,
  no handed forms); `stab_h0`: exactly 6 of the 48 cube symmetries keep the paper's lattice (three
  turns about the (1,1,1) axis and their products with the inversion).
* `h0_mem_iff`: the paper's lattice is `{x : x₁ + 3x₂ + 9x₃ ≡ 0 (mod 13)}`; `singer`: `{0,1,3,9}` is a
  perfect difference set mod 13.
* `paper_basis_span`, `paper_gram`, `paper_covolume`: the basis `(−3,0,1), (0,−1,3), (1,−3,0)` spans
  it, with the stated Gram matrix and covolume 26; `short10`, `short12`, `short14`, `shortest`: its
  shortest vectors are 6 of squared length 10, then 2 of 12 (on the three-fold axis) and 6 of 14.
-/

namespace Grp5

open HNF

/-- The block of thirteen in lattice coordinates. -/
def S13 : List V :=
  [![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
   ![1, -1, 0], ![-1, 1, 0], ![1, 0, -1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, 1]]

/-- In cube coordinates: the centre and the twelve vectors `(±1, ±1, 0)` and permutations. -/
theorem S13_cube : S13.map fccMap =
    [![0, 0, 0], ![1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![-1, 0, -1], ![0, 1, 1], ![0, -1, -1],
     ![0, 1, -1], ![0, -1, 1], ![1, 0, -1], ![-1, 0, 1], ![1, -1, 0], ![-1, 1, 0]] := by
  simp only [S13, List.map_cons, List.map_nil, fccMap_apply]
  decide

theorem S13_nodup : S13.Nodup := by decide

theorem S13_length : S13.length = 13 := rfl

theorem hnfFinset13_card : (hnfFinset 13).card = 183 := by decide +kernel

/-- There are exactly 183 sublattices of index 13. -/
theorem index13_count : {H : AddSubgroup V | H.index = 13}.ncard = 183 := by
  classical
  have := ncard_index_eq 13 (by norm_num) (fun _ => True)
  simp only [and_true, Finset.filter_true] at this
  rw [this, hnfFinset13_card]

/-- The eight good Hermite normal forms. -/
def good8 : List HNF :=
  [⟨1, 0, 2, 1, 8, 13⟩, ⟨1, 0, 3, 1, 5, 13⟩, ⟨1, 0, 4, 1, 10, 13⟩, ⟨1, 0, 5, 1, 3, 13⟩,
   ⟨1, 0, 7, 1, 9, 13⟩, ⟨1, 0, 8, 1, 2, 13⟩, ⟨1, 0, 9, 1, 7, 13⟩, ⟨1, 0, 10, 1, 4, 13⟩]

theorem good8_filter : (hnfFinset 13).filter (fun h => distinctB S13 h = true) = good8.toFinset := by
  decide +kernel

theorem good8_valid : ∀ h ∈ good8, h.Valid := by decide

/-- The sublattices of index 13 modulo which the thirteen points are distinct are exactly the eight. -/
theorem good13_iff (H : AddSubgroup V) :
    (H.index = 13 ∧ DistinctMod S13 H) ↔ ∃ h ∈ good8, H = h.lat := by
  constructor
  · rintro ⟨hi, hd⟩
    obtain ⟨h, hv, rfl⟩ := exists_hnf H (by omega)
    refine ⟨h, ?_, rfl⟩
    have hm : h ∈ (hnfFinset 13).filter (fun h => distinctB S13 h = true) := by
      rw [Finset.mem_filter, mem_hnfFinset (by norm_num), distinctB_iff _ _ hv, ← index_lat h hv]
      exact ⟨⟨hv, hi⟩, hd⟩
    rw [good8_filter] at hm
    exact List.mem_toFinset.1 hm
  · rintro ⟨h, hg, rfl⟩
    have hm : h ∈ (hnfFinset 13).filter (fun h => distinctB S13 h = true) := by
      rw [good8_filter]; exact List.mem_toFinset.2 hg
    rw [Finset.mem_filter, mem_hnfFinset (by norm_num)] at hm
    obtain ⟨⟨hv, hadf⟩, hb⟩ := hm
    exact ⟨by rw [index_lat h hv, hadf], (distinctB_iff _ _ hv).1 hb⟩

/-- Of the 183 sublattices of index 13 exactly 8 have the thirteen points as distinct residues. -/
theorem good13_count : {H : AddSubgroup V | H.index = 13 ∧ DistinctMod S13 H}.ncard = 8 := by
  classical
  rw [ncard_index_eq 13 (by norm_num)]
  rw [Finset.filter_congr (q := fun h => distinctB S13 h = true)]
  · rw [good8_filter]; decide
  · intro h hm
    rw [distinctB_iff _ _ ((mem_hnfFinset (by norm_num) h).1 hm).1]

/-- Each of the eight is a lattice tiling by the block: every lattice point is a block point plus a
translation, in exactly one way. -/
theorem block13_tiles (H : AddSubgroup V) (hi : H.index = 13) (hd : DistinctMod S13 H) :
    ∀ x : V, ∃! s, s ∈ S13 ∧ x - s ∈ H :=
  tiles_of_distinct S13 S13_nodup H hd hi (by decide)

/-- The same count in cube coordinates: sublattices of FCC of index 13 in FCC (26 in `ℤ³`). -/
theorem good13_count_cube :
    {L : AddSubgroup V | L ≤ fcc ∧ L.index = 2 * 13 ∧ DistinctMod (S13.map fccMap) L}.ncard = 8 := by
  rw [ncard_fcc_transfer]
  simp only [distinct_map_fcc]
  exact good13_count

theorem index13_count_cube : {L : AddSubgroup V | L ≤ fcc ∧ L.index = 2 * 13 ∧ True}.ncard = 183 := by
  rw [ncard_fcc_transfer]
  simpa using index13_count

/-! ## Symmetry -/

/-- Row test: does the cube symmetry `g` (in lattice coordinates) carry `lat h` onto `lat h'`? -/
def mapsTo (g : Mat) (h h' : HNF) : Bool :=
  (h'.red (mv (toLat g) h.r1) == 0) && (h'.red (mv (toLat g) h.r2) == 0) &&
  (h'.red (mv (toLat g) h.r3) == 0) && (h.red (mv (toLat (tr3 g)) h'.r1) == 0) &&
  (h.red (mv (toLat (tr3 g)) h'.r2) == 0) && (h.red (mv (toLat (tr3 g)) h'.r3) == 0)

theorem mapsTo_iff (g : Mat) (hg : g ∈ signed48) (h h' : HNF) (hv : h.Valid) (hv' : h'.Valid) :
    mapsTo g h h' = true ↔ h.lat.map (mv (toLat g)) = h'.lat := by
  have hs := toLat_spec g hg
  rw [map_lat_eq_iff _ _ hs.2.2.1 hs.2.2.2, mem_lat_iff_red _ hv', mem_lat_iff_red _ hv',
    mem_lat_iff_red _ hv', mem_lat_iff_red _ hv, mem_lat_iff_red _ hv, mem_lat_iff_red _ hv]
  simp only [mapsTo, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem good8_rot_check : ∀ h ∈ good8, ∀ h' ∈ good8, ∃ g ∈ rot24, mapsTo g h h' = true := by
  decide

/-- The 24 turns of the cube carry each of the eight lattices to each other one. -/
theorem good8_rot_transitive : ∀ h ∈ good8, ∀ h' ∈ good8,
    ∃ g ∈ rot24, h.lat.map (mv (toLat g)) = h'.lat := by
  intro h hh h' hh'
  obtain ⟨g, hg, hm⟩ := good8_rot_check h hh h' hh'
  exact ⟨g, hg, (mapsTo_iff g (List.mem_of_mem_filter hg) h h' (good8_valid h hh)
    (good8_valid h' hh')).1 hm⟩

/-- The paper's lattice (basis `(−3,0,1), (0,−1,3), (1,−3,0)` in cube coordinates). -/
def h0 : HNF := ⟨1, 0, 10, 1, 4, 13⟩

theorem h0_good : h0 ∈ good8 := by decide

/-- The six symmetries keeping it: identity, the turns `(x,y,z) ↦ (y,z,x)`, `(z,x,y)`, and their
products with the inversion. -/
def stab6 : List Mat :=
  [spMat 0 1 2 1 1 1, spMat 0 1 2 (-1) (-1) (-1), spMat 1 2 0 1 1 1, spMat 1 2 0 (-1) (-1) (-1),
   spMat 2 0 1 1 1 1, spMat 2 0 1 (-1) (-1) (-1)]

theorem stab_check : signed48.filter (fun g => mapsTo g h0 h0) = stab6 := by decide

/-- Point group of the tiling: exactly the six symmetries `stab6` of the 48 keep the lattice. -/
theorem stab_h0 : ∀ g ∈ signed48, (h0.lat.map (mv (toLat g)) = h0.lat ↔ g ∈ stab6) := by
  intro g hg
  rw [← mapsTo_iff g hg h0 h0 (by decide) (by decide), ← stab_check, List.mem_filter]
  simp [hg]

theorem stab6_length : stab6.length = 6 := rfl

/-- The paper's lattice is the kernel of `x ↦ x₁ + 3x₂ + 9x₃ mod 13` (Kovačević's form). -/
theorem h0_mem_iff (x : V) : x ∈ h0.lat ↔ (13 : ℤ) ∣ x 0 + 3 * x 1 + 9 * x 2 := by
  rw [mem_lat_iff_red _ (by decide)]
  constructor
  · intro hr
    have := congrFun hr 2
    simp [red2, h0] at this
    omega
  · intro hd
    refine vec3_ext ?_ ?_ ?_ <;> simp [red0, red1, red2, h0] <;> omega

/-- `{0, 1, 3, 9}` is a perfect difference set modulo 13 (Singer): every nonzero residue is a
difference of two of its elements in exactly one way. -/
theorem singer : ∀ r : ZMod 13, r ≠ 0 →
    (((({0, 1, 3, 9} : Finset (ZMod 13)) ×ˢ ({0, 1, 3, 9} : Finset (ZMod 13))).filter
      fun p => p.1 - p.2 = r).card = 1) := by
  decide

/-! ## The paper's basis, Gram matrix and shortest vectors -/

def u1 : V := ![-2, -1, 2]
def u2 : V := ![-2, 2, 1]
def u3 : V := ![-1, 2, -2]

theorem paper_basis_cube : fccMap u1 = ![-3, 0, 1] ∧ fccMap u2 = ![0, -1, 3] ∧
    fccMap u3 = ![1, -3, 0] := by
  simp only [fccMap_apply, u1, u2, u3]; decide

/-- The paper's three vectors span the lattice. -/
theorem paper_basis_span : AddSubgroup.closure {u1, u2, u3} = h0.lat := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> rw [SetLike.mem_coe, mem_lat_iff_red _ (by decide)] <;> decide
  · have m1 : u1 ∈ AddSubgroup.closure ({u1, u2, u3} : Set V) := AddSubgroup.subset_closure (by simp)
    have m2 : u2 ∈ AddSubgroup.closure ({u1, u2, u3} : Set V) := AddSubgroup.subset_closure (by simp)
    have m3 : u3 ∈ AddSubgroup.closure ({u1, u2, u3} : Set V) := AddSubgroup.subset_closure (by simp)
    set K := AddSubgroup.closure ({u1, u2, u3} : Set V)
    rw [lat_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · have := K.add_mem (K.add_mem (K.zsmul_mem m1 (-2)) (K.zsmul_mem m2 4)) (K.zsmul_mem m3 (-5))
      convert this using 1; simp only [r1, h0, u1, u2, u3]; decide
    · have := K.add_mem (K.add_mem (K.zsmul_mem m1 (-1)) (K.zsmul_mem m2 2)) (K.zsmul_mem m3 (-2))
      convert this using 1; simp only [r2, h0, u1, u2, u3]; decide
    · have := K.add_mem (K.add_mem (K.zsmul_mem m1 (-2)) (K.zsmul_mem m2 5)) (K.zsmul_mem m3 (-6))
      convert this using 1; simp only [r3, h0, u1, u2, u3]; decide

def dot (x y : V) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Gram matrix `[[10, 3, −3], [3, 10, 3], [−3, 3, 10]]` of the cube-coordinate basis. -/
theorem paper_gram :
    let w1 : V := ![-3, 0, 1]; let w2 : V := ![0, -1, 3]; let w3 : V := ![1, -3, 0]
    dot w1 w1 = 10 ∧ dot w2 w2 = 10 ∧ dot w3 w3 = 10 ∧ dot w1 w2 = 3 ∧ dot w1 w3 = -3 ∧
      dot w2 w3 = 3 := by decide

/-- Covolume 26: the determinant of the cube-coordinate basis is `−26` (each FCC cell has volume 2). -/
theorem paper_covolume : det3 !![-3, 0, 1; 0, -1, 3; 1, -3, 0] = -26 := by decide

/-- Squared length in cube coordinates. -/
def normSq (x : V) : ℤ := dot (fccMap x) (fccMap x)

theorem normSq_eq (x : V) : normSq x = (x 0 + x 1) ^ 2 + (x 0 + x 2) ^ 2 + (x 1 + x 2) ^ 2 := by
  simp only [normSq, dot, fccMap_apply]
  simp; ring

theorem box_of_normSq (x : V) (h : normSq x ≤ 14) :
    -4 ≤ x 0 ∧ x 0 ≤ 4 ∧ -4 ≤ x 1 ∧ x 1 ≤ 4 ∧ -4 ≤ x 2 ∧ x 2 ≤ 4 := by
  rw [normSq_eq] at h
  have a : (x 0 + x 1) ^ 2 ≤ 14 := by nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1 + x 2)]
  have b : (x 0 + x 2) ^ 2 ≤ 14 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2)]
  have c : (x 1 + x 2) ^ 2 ≤ 14 := by nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 1)]
  have a' : -3 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 3 := by constructor <;> nlinarith
  have b' : -3 ≤ x 0 + x 2 ∧ x 0 + x 2 ≤ 3 := by constructor <;> nlinarith
  have c' : -3 ≤ x 1 + x 2 ∧ x 1 + x 2 ≤ 3 := by constructor <;> nlinarith
  omega

/-- Box check: every lattice vector of squared length at most 14 is one of the 6 + 2 + 6 listed. -/
def short14 : List V :=
  [![-2, -1, 2], ![-2, 2, 1], ![-1, 2, -2], ![1, -2, 2], ![2, -2, -1], ![2, 1, -2],
   ![-1, -1, -1], ![1, 1, 1],
   ![-3, 1, 0], ![-1, 0, 3], ![0, -3, 1], ![0, 3, -1], ![1, 0, -3], ![3, -1, 0]]

theorem box_check : ∀ a ∈ Finset.Icc (-4 : ℤ) 4, ∀ b ∈ Finset.Icc (-4 : ℤ) 4,
    ∀ c ∈ Finset.Icc (-4 : ℤ) 4,
      (h0.red ![a, b, c] = 0 ∧ normSq ![a, b, c] ≤ 14 ∧ ![a, b, c] ≠ 0) → ![a, b, c] ∈ short14 := by
  decide

theorem short14_spec : ∀ x ∈ short14, x ∈ h0.lat ∧ x ≠ 0 := by
  intro x hx
  rw [mem_lat_iff_red _ (by decide)]
  revert x; decide

theorem mem_short14 (x : V) : (x ∈ h0.lat ∧ x ≠ 0 ∧ normSq x ≤ 14) ↔ x ∈ short14 := by
  constructor
  · rintro ⟨hx, hne, hn⟩
    obtain ⟨a0, a1, b0, b1, c0, c1⟩ := box_of_normSq x hn
    have hxv : x = ![x 0, x 1, x 2] := vec3_ext rfl rfl rfl
    rw [hxv] at hx hne hn ⊢
    rw [mem_lat_iff_red _ (by decide)] at hx
    exact box_check _ (Finset.mem_Icc.2 ⟨a0, a1⟩) _ (Finset.mem_Icc.2 ⟨b0, b1⟩) _
      (Finset.mem_Icc.2 ⟨c0, c1⟩) ⟨hx, hn, hne⟩
  · intro hx
    refine ⟨(short14_spec x hx).1, (short14_spec x hx).2, ?_⟩
    revert x; decide

/-- No nonzero vector of the lattice is shorter than `√10`. -/
theorem shortest (x : V) (hx : x ∈ h0.lat) (hne : x ≠ 0) : 10 ≤ normSq x := by
  by_contra hlt
  push Not at hlt
  have hm := (mem_short14 x).1 ⟨hx, hne, by omega⟩
  have key : ∀ y ∈ short14, 10 ≤ normSq y := by decide
  exact absurd (key x hm) (by omega)

theorem short_lengths : short14.map normSq = [10, 10, 10, 10, 10, 10, 12, 12, 14, 14, 14, 14, 14, 14] := by
  decide

/-- Exactly 6 lattice vectors of squared length 10. -/
theorem short10 : {x : V | x ∈ h0.lat ∧ normSq x = 10}.ncard = 6 := by
  have : {x : V | x ∈ h0.lat ∧ normSq x = 10} = ↑((short14.filter (fun x => normSq x = 10)).toFinset) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, List.toFinset_filter, List.mem_toFinset, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hn⟩
      have hne : x ≠ 0 := by rintro rfl; simp [normSq, dot] at hn
      exact ⟨(mem_short14 x).1 ⟨hx, hne, by omega⟩, hn⟩
    · rintro ⟨hm, hn⟩
      exact ⟨((mem_short14 x).2 hm).1, hn⟩
  rw [this, Set.ncard_coe_finset]; decide

/-- Exactly 2 of squared length 12: `±(2,2,2)` in cube coordinates, on a three-fold axis. -/
theorem short12 : {x : V | x ∈ h0.lat ∧ normSq x = 12}.ncard = 2 ∧
    (∀ x ∈ h0.lat, normSq x = 12 → fccMap x = ![2, 2, 2] ∨ fccMap x = ![-2, -2, -2]) := by
  have hs : {x : V | x ∈ h0.lat ∧ normSq x = 12} = ↑((short14.filter (fun x => normSq x = 12)).toFinset) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, List.toFinset_filter, List.mem_toFinset, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hn⟩
      have hne : x ≠ 0 := by rintro rfl; simp [normSq, dot] at hn
      exact ⟨(mem_short14 x).1 ⟨hx, hne, by omega⟩, hn⟩
    · rintro ⟨hm, hn⟩
      exact ⟨((mem_short14 x).2 hm).1, hn⟩
  refine ⟨by rw [hs, Set.ncard_coe_finset]; decide, ?_⟩
  intro x hx hn
  have hne : x ≠ 0 := by rintro rfl; simp [normSq, dot] at hn
  have hm := (mem_short14 x).1 ⟨hx, hne, by omega⟩
  have key : (short14.filter (fun y => normSq y = 12)).map fccMap = [![-2, -2, -2], ![2, 2, 2]] := by
    decide
  have hmem : fccMap x ∈ (short14.filter (fun y => normSq y = 12)).map fccMap :=
    List.mem_map_of_mem (List.mem_filter.2 ⟨hm, by simpa using hn⟩)
  rw [key] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  exact hmem.symm

/-- Exactly 6 of squared length 14. -/
theorem short14_count : {x : V | x ∈ h0.lat ∧ normSq x = 14}.ncard = 6 := by
  have : {x : V | x ∈ h0.lat ∧ normSq x = 14} = ↑((short14.filter (fun x => normSq x = 14)).toFinset) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, List.toFinset_filter, List.mem_toFinset, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hn⟩
      have hne : x ≠ 0 := by rintro rfl; simp [normSq, dot] at hn
      exact ⟨(mem_short14 x).1 ⟨hx, hne, by omega⟩, hn⟩
    · rintro ⟨hm, hn⟩
      exact ⟨((mem_short14 x).2 hm).1, hn⟩
  rw [this, Set.ncard_coe_finset]; decide

end Grp5
