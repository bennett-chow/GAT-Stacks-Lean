/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.FurtherComparisons
public import GenericTypeI.Statements.Section16
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Real.Cardinality
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Tower

/-!
# Section 16: line replacements, cubic endpoints, and response continuity

This file audits and proves the measure-theoretic and continuity cores of
`paper/generic-type-i.tex` lines 25220--25455 and 25922--26109.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Finset MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.SpaceOfMetrics
open scoped BigOperators ENNReal Topology Manifold ContDiff

namespace GenericTypeI

/-! ## Abstract Lipschitz graph covers -/

section GraphCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph of `φ` over `ker P` in the direction `n`. -/
def sec16Graph (P : E →ₗ[ℝ] ℝ) (n : E) (φ : E → ℝ) : Set E :=
  {x | ∃ z : LinearMap.ker P, x = (z : E) + φ (z : E) • n}

/-- The original projection of `x` onto `ker P` when `P e = 1`. -/
def sec16Proj (P : E →ₗ[ℝ] ℝ) (e : E) (x : E) : E := x - P x • e

lemma sec16Proj_mem_ker (P : E →ₗ[ℝ] ℝ) (e : E) (hPe : P e = 1) (x : E) :
    sec16Proj P e x ∈ LinearMap.ker P := by
  rw [LinearMap.mem_ker, sec16Proj, map_sub, map_smul, hPe]
  simp

/-- A set satisfying the cone condition in the direction `e` is one Lipschitz graph over
`ker P`.  This is the single-piece core of the reflected assertion of
`cor:line-replacements`. -/
theorem sec16LipschitzGraphCover_of_cone
    {k : ℕ} (P : (Fin k → ℝ) →ₗ[ℝ] ℝ) (e : Fin k → ℝ) (hPe : P e = 1)
    (C : ℝ) (hC : 0 ≤ C) (T : Set (Fin k → ℝ))
    (hcone : ∀ x ∈ T, ∀ y ∈ T,
      |P x - P y| ≤ C * dist (sec16Proj P e x) (sec16Proj P e y)) :
    sec16LipschitzGraphCover k T := by
  classical
  let Z : Set (Fin k → ℝ) := sec16Proj P e '' T
  let φZ : (Fin k → ℝ) → ℝ := fun z =>
    if hz : z ∈ Z then P (Classical.choose hz) else 0
  have hφZ_proj : ∀ x ∈ T, φZ (sec16Proj P e x) = P x := by
    intro x hx
    have hmem : sec16Proj P e x ∈ Z := ⟨x, hx, rfl⟩
    dsimp [φZ]
    rw [dite_eq_left hmem]
    set x' := Classical.choose hmem with hx'
    have hx'T : x' ∈ T := (Classical.choose_spec hmem).1
    have hproj : sec16Proj P e x' = sec16Proj P e x := (Classical.choose_spec hmem).2
    have hzero := hcone x' hx'T x hx
    rw [hproj, dist_self, mul_zero] at hzero
    have hP : P x' = P x := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
    simpa [hx'] using hP
  have hφZ_lip : LipschitzOnWith ⟨C, hC⟩ φZ Z := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    obtain ⟨x0, hx0T, rfl⟩ := hx
    obtain ⟨y0, hy0T, rfl⟩ := hy
    rw [hφZ_proj x0 hx0T, hφZ_proj y0 hy0T]
    exact hcone x0 hx0T y0 hy0T
  obtain ⟨Φ, hΦ_lip, hΦ_eq⟩ := hφZ_lip.extend_real
  have hP_ne : P ≠ 0 := by
    intro h
    have : P e = 0 := by rw [h]; rfl
    linarith
  have he_ne : e ∉ LinearMap.ker P := by
    rw [LinearMap.mem_ker]
    intro h
    rw [hPe] at h
    exact zero_ne_one h.symm
  refine ⟨fun _ => P, fun _ => e, fun _ => Φ, C, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hP_ne
  · intro j
    exact he_ne
  · intro j
    exact fun x y => hΦ_lip.dist_le_mul x y
  · intro x hx
    refine mem_iUnion.mpr ⟨0, ?_⟩
    refine ⟨⟨sec16Proj P e x, sec16Proj_mem_ker P e hPe x⟩, ?_⟩
    change x = sec16Proj P e x + Φ (sec16Proj P e x) • e
    rw [← hΦ_eq (mem_image_of_mem _ hx), hφZ_proj x hx]
    simp [sec16Proj]


/-- Scaling the direction `n` by `lam` and the height by `lam⁻¹` does not change the graph. -/
lemma sec16Graph_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →ₗ[ℝ] ℝ) (n : E) (φ : E → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    sec16Graph P (lam • n) (fun z => φ z / lam) = sec16Graph P n φ := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hlam]
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hlam]

/-- A countable union of Lipschitz graphs with possibly unbounded constants is a
`sec16LipschitzGraphCover`: scaling each normal direction normalizes all constants to one. -/
theorem sec16LipschitzGraphCover_of_graphs
    {k : ℕ} (S : Set (Fin k → ℝ))
    (P : ℕ → (Fin k → ℝ) →ₗ[ℝ] ℝ) (n : ℕ → Fin k → ℝ)
    (φ : ℕ → (Fin k → ℝ) → ℝ) (K : ℕ → ℝ)
    (hP : ∀ j, P j ≠ 0) (hn : ∀ j, n j ∉ LinearMap.ker (P j))
    (hφ : ∀ j, sec16LipschitzWith (K j) (φ j))
    (hcover : S ⊆ ⋃ j, sec16Graph (P j) (n j) (φ j)) :
    sec16LipschitzGraphCover k S := by
  classical
  let lam : ℕ → ℝ := fun j => max (K j) 1
  have hlampos : ∀ j, 0 < lam j := fun j =>
    lt_of_lt_of_le zero_lt_one (le_max_right (K j) 1)
  have hlamne : ∀ j, lam j ≠ 0 := fun j => (hlampos j).ne'
  refine ⟨P, fun j => lam j • n j, fun j z => φ j z / lam j, 1, hP, ?_, ?_, ?_⟩
  · intro j
    rw [LinearMap.mem_ker]
    intro h
    have h' : lam j * P j (n j) = 0 := by
      simpa [map_smul] using h
    have hn0 : P j (n j) = 0 := (mul_eq_zero.mp h').resolve_left (hlamne j)
    exact (hn j) (by rwa [LinearMap.mem_ker])
  · intro j x y
    have h := hφ j x y
    have h' : |φ j x - φ j y| ≤ K j * dist x y := by
      simpa [Real.dist_eq] using h
    have hdiv : |φ j x / lam j - φ j y / lam j| = |φ j x - φ j y| / lam j := by
      rw [div_sub_div_same, abs_div, abs_of_pos (hlampos j)]
    change |φ j x / lam j - φ j y / lam j| ≤ 1 * dist x y
    rw [hdiv]
    have hKle : K j ≤ lam j := le_max_left (K j) 1
    have h1 : (0 : ℝ) < lam j := hlampos j
    calc
      |φ j x - φ j y| / lam j ≤ (K j * dist x y) / lam j := by
        exact div_le_div_of_nonneg_right h' (le_of_lt h1)
      _ = (K j / lam j) * dist x y := by ring
      _ ≤ 1 * dist x y := by
        gcongr
        exact (div_le_one h1).mpr hKle
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change x ∈ sec16Graph (P j) (lam j • n j) (fun z => φ j z / lam j)
    rw [sec16Graph_smul _ _ _ (hlamne j)]
    exact hj


/-- The single-piece cone condition produces an explicit Lipschitz graph. -/
lemma sec16_exists_graph_of_cone
    {k : ℕ} (P : (Fin k → ℝ) →ₗ[ℝ] ℝ) (e : Fin k → ℝ) (hPe : P e = 1)
    (C : ℝ) (hC : 0 ≤ C) (T : Set (Fin k → ℝ))
    (hcone : ∀ x ∈ T, ∀ y ∈ T,
      |P x - P y| ≤ C * dist (sec16Proj P e x) (sec16Proj P e y)) :
    ∃ (P' : (Fin k → ℝ) →ₗ[ℝ] ℝ) (n' : Fin k → ℝ)
      (φ' : (Fin k → ℝ) → ℝ) (K : ℝ),
      P' ≠ 0 ∧ n' ∉ LinearMap.ker P' ∧ sec16LipschitzWith K φ' ∧
        T ⊆ sec16Graph P' n' φ' := by
  classical
  let Z : Set (Fin k → ℝ) := sec16Proj P e '' T
  let φZ : (Fin k → ℝ) → ℝ := fun z =>
    if hz : z ∈ Z then P (Classical.choose hz) else 0
  have hφZ_proj : ∀ x ∈ T, φZ (sec16Proj P e x) = P x := by
    intro x hx
    have hmem : sec16Proj P e x ∈ Z := ⟨x, hx, rfl⟩
    dsimp [φZ]
    rw [dite_eq_left hmem]
    set x' := Classical.choose hmem with hx'
    have hx'T : x' ∈ T := (Classical.choose_spec hmem).1
    have hproj : sec16Proj P e x' = sec16Proj P e x := (Classical.choose_spec hmem).2
    have hzero := hcone x' hx'T x hx
    rw [hproj, dist_self, mul_zero] at hzero
    have hP : P x' = P x := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
    simpa [hx'] using hP
  have hφZ_lip : LipschitzOnWith ⟨C, hC⟩ φZ Z := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    obtain ⟨x0, hx0T, rfl⟩ := hx
    obtain ⟨y0, hy0T, rfl⟩ := hy
    rw [hφZ_proj x0 hx0T, hφZ_proj y0 hy0T]
    exact hcone x0 hx0T y0 hy0T
  obtain ⟨Φ, hΦ_lip, hΦ_eq⟩ := hφZ_lip.extend_real
  have hP_ne : P ≠ 0 := by
    intro h
    have : P e = 0 := by rw [h]; rfl
    linarith
  have he_ne : e ∉ LinearMap.ker P := by
    rw [LinearMap.mem_ker]
    intro h
    rw [hPe] at h
    exact zero_ne_one h.symm
  refine ⟨P, e, Φ, C, hP_ne, he_ne, ?_, ?_⟩
  · intro x y
    exact hΦ_lip.dist_le_mul x y
  · intro x hx
    refine ⟨⟨sec16Proj P e x, sec16Proj_mem_ker P e hPe x⟩, ?_⟩
    change x = sec16Proj P e x + Φ (sec16Proj P e x) • e
    rw [← hΦ_eq (mem_image_of_mem _ hx), hφZ_proj x hx]
    simp [sec16Proj]

/-- A countable cover by cone pieces gives a `sec16LipschitzGraphCover`. -/
theorem sec16LipschitzGraphCover_of_conePieces
    {k : ℕ} (S : Set (Fin k → ℝ))
    (P : ℕ → (Fin k → ℝ) →ₗ[ℝ] ℝ) (e : ℕ → Fin k → ℝ)
    (hPe : ∀ j, P j (e j) = 1) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (T : ℕ → Set (Fin k → ℝ))
    (hcone : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j,
      |P j x - P j y| ≤ C j * dist (sec16Proj (P j) (e j) x)
        (sec16Proj (P j) (e j) y))
    (hcover : S ⊆ ⋃ j, T j) :
    sec16LipschitzGraphCover k S := by
  classical
  choose P' n' φ' K hP' hn' hφ' hsub using fun j =>
    sec16_exists_graph_of_cone (P j) (e j) (hPe j) (C j) (hC j) (T j) (hcone j)
  refine sec16LipschitzGraphCover_of_graphs S P' n' φ' K hP' hn' hφ' ?_
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
  exact mem_iUnion.mpr ⟨j, hsub j hj⟩


/-- A function with a quadratic bound on an interval is constant there. -/
lemma sec16_eq_const_of_quadratic
    {f : ℝ → ℝ} {a b C : ℝ}
    (h : ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, |f y - f y'| ≤ C * (y - y') ^ 2) :
    ∀ y ∈ Icc a b, f y = f a := by
  intro y hy
  rcases le_or_gt y a with hya | hya
  · have hya' : y = a := le_antisymm hya hy.1
    simp [hya']
  have hstep_nonneg : 0 ≤ (y - a) := sub_nonneg.mpr hya.le
  have hbound : ∀ n : ℕ, 0 < n → |f y - f a| ≤ C * (y - a) ^ 2 / n := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    let step : ℝ := (y - a) / n
    let pt : ℕ → ℝ := fun i => a + i * step
    have hstep : 0 ≤ step := div_nonneg hstep_nonneg (le_of_lt hnR)
    have hpt0 : pt 0 = a := by simp [pt]
    have hptn : pt n = y := by
      dsimp [pt, step]
      field_simp [hnR.ne']
      ring
    have hmem : ∀ i ≤ n, pt i ∈ Icc a b := by
      intro i hi
      constructor
      · dsimp [pt]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) * step :=
          mul_nonneg (Nat.cast_nonneg i) hstep
        linarith
      · have hle : pt i ≤ pt n := by
          dsimp [pt]
          gcongr
        rw [hptn] at hle
        exact hle.trans hy.2
    have hdiff : f y - f a = ∑ i ∈ Finset.range n, (f (pt (i + 1)) - f (pt i)) := by
      rw [← hptn, ← hpt0]
      exact (sum_range_sub (fun i => f (pt i)) n).symm
    rw [hdiff]
    calc
      |∑ i ∈ Finset.range n, (f (pt (i + 1)) - f (pt i))|
          ≤ ∑ i ∈ Finset.range n, |f (pt (i + 1)) - f (pt i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, C * (pt (i + 1) - pt i) ^ 2 := by
        apply sum_le_sum
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        exact h (pt (i + 1)) (hmem (i + 1) (by omega)) (pt i) (hmem i (by omega))
      _ = ∑ i ∈ Finset.range n, C * step ^ 2 := by
        apply sum_congr rfl
        intro i hi
        have hstep_i : pt (i + 1) - pt i = step := by
          dsimp [pt]
          push_cast
          ring
        rw [hstep_i]
      _ = n * (C * step ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = C * (y - a) ^ 2 / n := by
        dsimp [step]
        field_simp [hnR.ne']
  have hle : |f y - f a| ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (C * (y - a) ^ 2))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hbound n hn
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))


/-- A countable union of compact quadratic-fiber graph pieces has zero
`(k - 1/2)`-dimensional Hausdorff measure.  This is the geometric core of the second
assertion of `cor:line-replacements`. -/
theorem sec16HausdorffNullCover_of_quadraticPieces
    {k : ℕ} (hk : 1 ≤ k)
    (P : ℕ → (Fin k → ℝ) →ₗ[ℝ] ℝ) (e : ℕ → Fin k → ℝ)
    (hPe : ∀ j, P j (e j) = 1)
    (Z : ℕ → Set (Fin k → ℝ)) (hZ : ∀ j, IsCompact (Z j))
    (hZker : ∀ j, Z j ⊆ LinearMap.ker (P j))
    (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (f : ℕ → (Fin k → ℝ) → ℝ → ℝ)
    (hquad : ∀ j, ∃ C : ℝ, ∀ z ∈ Z j, ∀ y ∈ Icc (a j) (b j),
      ∀ z' ∈ Z j, ∀ y' ∈ Icc (a j) (b j),
        |f j z y - f j z' y'| ≤ C * (dist z z' + (y - y') ^ 2))
    (S : Set (Fin k → ℝ))
    (hcover : S ⊆ ⋃ j, {x : Fin k → ℝ | ∃ z ∈ Z j, ∃ y ∈ Icc (a j) (b j),
      x = z + f j z y • e j}) :
    sec16HausdorffNullCover ((k : ℝ) - 1 / 2) S := by
  classical
  have hP : ∀ j, P j ≠ 0 := by
    intro j h
    have : P j (e j) = 0 := by rw [h]; rfl
    linarith [hPe j]
  choose C hC using hquad
  let f0 : ℕ → (Fin k → ℝ) → ℝ := fun j z => f j z (a j)
  have hfiber : ∀ j (z : Fin k → ℝ), z ∈ Z j → ∀ y ∈ Icc (a j) (b j),
      f j z y = f j z (a j) := by
    intro j z hz y hy
    have hquad_z : ∀ y ∈ Icc (a j) (b j), ∀ y' ∈ Icc (a j) (b j),
        |f j z y - f j z y'| ≤ C j * (y - y') ^ 2 := by
      intro y hy y' hy'
      have h := hC j z hz y hy z hz y' hy'
      simpa using h
    exact sec16_eq_const_of_quadratic hquad_z y hy
  let g : ℕ → (Fin k → ℝ) → Fin k → ℝ := fun j z => z + f0 j z • e j
  have hg_lip : ∀ j, LipschitzOnWith
      ⟨1 + |C j| * ‖e j‖, by positivity⟩ (g j) (Z j) := by
    intro j
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro z hz z' hz'
    have hf : |f0 j z - f0 j z'| ≤ |C j| * dist z z' := by
      have h := hC j z hz (a j) (left_mem_Icc.mpr (hab j))
        z' hz' (a j) (left_mem_Icc.mpr (hab j))
      have h' : |f j z (a j) - f j z' (a j)| ≤ C j * dist z z' := by
        simpa using h
      exact h'.trans (mul_le_mul_of_nonneg_right (le_abs_self (C j)) dist_nonneg)
    have hdist : dist (f0 j z • e j) (f0 j z' • e j) =
        |f0 j z - f0 j z'| * ‖e j‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      dist (g j z) (g j z')
          ≤ dist z z' + dist (f0 j z • e j) (f0 j z' • e j) := by
            exact dist_add_add_le _ _ _ _
      _ = dist z z' + |f0 j z - f0 j z'| * ‖e j‖ := by rw [hdist]
      _ ≤ dist z z' + (|C j| * dist z z') * ‖e j‖ := by gcongr
      _ = (1 + |C j| * ‖e j‖) * dist z z' := by ring
  have hfinrank : ∀ j, Module.finrank ℝ (LinearMap.ker (P j)) = k - 1 := by
    intro j
    have hsurj : Function.Surjective (P j) := by
      intro y
      by_cases hy : y = 0
      · exact ⟨0, by simp [hy]⟩
      · have hex : ∃ v : Fin k → ℝ, P j v ≠ 0 := by
          by_contra h
          apply hP j
          apply LinearMap.ext
          intro v
          by_contra hv
          exact h ⟨v, hv⟩
        obtain ⟨v, hv⟩ := hex
        exact ⟨(y / P j v) • v, by
          rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    have h := LinearMap.finrank_range_add_finrank_ker (P j)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top ℝ ℝ,
      Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  have hdim_le : ∀ j, dimH (g j '' Z j) ≤ (k - 1 : ℕ) := by
    intro j
    let Sj : Set (LinearMap.ker (P j)) := {z | (z : Fin k → ℝ) ∈ Z j}
    have hpre : Subtype.val '' Sj = Z j := by
      apply image_preimage_eq_of_subset
      intro x hx
      exact ⟨⟨x, hZker j hx⟩, rfl⟩
    have hiso : Isometry (Subtype.val : (LinearMap.ker (P j)) → Fin k → ℝ) :=
      isometry_subtype_coe
    have hdimZ : dimH (Z j) = dimH Sj := by
      rw [← hpre, hiso.dimH_image]
    calc
      dimH (g j '' Z j) ≤ dimH (Z j) := (hg_lip j).dimH_image_le
      _ = dimH Sj := hdimZ
      _ ≤ dimH (univ : Set (LinearMap.ker (P j))) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ (LinearMap.ker (P j)) :=
        Real.dimH_univ_eq_finrank (LinearMap.ker (P j))
      _ = ((k - 1 : ℕ) : ℝ≥0∞) := by rw [hfinrank j]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let d : NNReal := ⟨(k : ℝ) - 1 / 2, by linarith⟩
  have hlt : ∀ j, dimH (g j '' Z j) < (d : ℝ≥0∞) := by
    intro j
    have hnat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]
      norm_num
    have hd_coe : (d : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) - 1 / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    have hlt_nat : ((k - 1 : ℕ) : ℝ≥0∞) < (d : ℝ≥0∞) := by
      rw [hd_coe, ← ENNReal.ofReal_natCast]
      rw [ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < (k : ℝ) - 1 / 2 by linarith)]
      rw [hnat]
      linarith
    exact lt_of_le_of_lt (hdim_le j) hlt_nat
  refine ⟨fun j => g j '' Z j, ?_, ?_, ?_⟩
  · intro j
    exact (hZ j).image_of_continuousOn (hg_lip j).continuousOn
  · intro x hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨z, hz, y, hy, rfl⟩ := hxj
    refine mem_iUnion.mpr ⟨j, ?_⟩
    refine ⟨z, hz, ?_⟩
    rw [hfiber j z hz y hy]
  · intro j
    have hdreal : (d : ℝ) = (k : ℝ) - 1 / 2 := rfl
    rw [← hdreal]
    exact hausdorffMeasure_of_dimH_lt (d := d) (hlt j)

end GraphCover


/-! ## Scaling the shape functional of a marked witness -/

section WitnessScaling

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [MeasurableSpace M] [BorelSpace M]

/-- Replace the axial-shape functional `Λ` of a marked witness by `c • Λ`, provided the scaled
functional still satisfies `IsChartResponseFunctionals` for the same flow and chart. When a
Lichnerowicz-heat solution exists for a tensor with nonzero `shape`, `sec16ScaleShape_forces_one`
shows that `hchart` forces `c = 1`. -/
def sec16ScaleShape {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 1 / (L.n : ℝ) < c * |w.functionals.shape L.tensor|)
    (hchart : IsChartResponseFunctionals X w.flow L.kind w.chart w.chart_smooth
      w.chart_immersion (L.cstar : ℝ) standardCutoffProfile
      { time := w.functionals.time, shape := c • w.functionals.shape,
        reflectedCoeff := w.functionals.reflectedCoeff }) :
    MarkedWitness X L :=
  { w with
    functionals :=
      { time := w.functionals.time, shape := c • w.functionals.shape,
        reflectedCoeff := w.functionals.reflectedCoeff }
    func_time := w.func_time
    func_shape := by
      simp [w.func_shape]
    func_is_chart_response := hchart
    response := by
      simpa [abs_mul, abs_of_nonneg hc0] using hc
    regular := by
      constructor
      · simpa using w.regular.1
      · intro A
        have h := w.regular.2 A
        calc
          |(c • w.functionals.shape) A| = c * |w.functionals.shape A| := by
            rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0]
          _ ≤ 1 * |w.functionals.shape A| := by
            gcongr
          _ = |w.functionals.shape A| := one_mul _
          _ ≤ (L.Creg : ℝ) * tensorCNormSup L.background 0 A := h
  }

omit [MeasurableSpace M] [BorelSpace M] in
@[simp]
lemma sec16ScaleShape_metric {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 1 / (L.n : ℝ) < c * |w.functionals.shape L.tensor|)
    (hchart : IsChartResponseFunctionals X w.flow L.kind w.chart w.chart_smooth
      w.chart_immersion (L.cstar : ℝ) standardCutoffProfile
      { time := w.functionals.time, shape := c • w.functionals.shape,
        reflectedCoeff := w.functionals.reflectedCoeff }) :
    (sec16ScaleShape w c hc0 hc1 hc hchart).metric = w.metric := rfl

omit [MeasurableSpace M] [BorelSpace M] in
@[simp]
lemma sec16ScaleShape_shape {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 1 / (L.n : ℝ) < c * |w.functionals.shape L.tensor|)
    (hchart : IsChartResponseFunctionals X w.flow L.kind w.chart w.chart_smooth
      w.chart_immersion (L.cstar : ℝ) standardCutoffProfile
      { time := w.functionals.time, shape := c • w.functionals.shape,
        reflectedCoeff := w.functionals.reflectedCoeff })
    (A : SymmTensor02Field _ M) :
    (sec16ScaleShape w c hc0 hc1 hc hchart).functionals.shape A = c * w.functionals.shape A := by
  simp [sec16ScaleShape]

omit [MeasurableSpace M] [BorelSpace M] in
@[simp]
lemma sec16ScaleShape_chart {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 1 / (L.n : ℝ) < c * |w.functionals.shape L.tensor|)
    (hchart : IsChartResponseFunctionals X w.flow L.kind w.chart w.chart_smooth
      w.chart_immersion (L.cstar : ℝ) standardCutoffProfile
      { time := w.functionals.time, shape := c • w.functionals.shape,
        reflectedCoeff := w.functionals.reflectedCoeff }) :
    (sec16ScaleShape w c hc0 hc1 hc hchart).chart = w.chart := rfl

omit [MeasurableSpace M] [BorelSpace M] in
@[simp]
lemma sec16ScaleShape_flow {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 1 / (L.n : ℝ) < c * |w.functionals.shape L.tensor|)
    (hchart : IsChartResponseFunctionals X w.flow L.kind w.chart w.chart_smooth
      w.chart_immersion (L.cstar : ℝ) standardCutoffProfile
      { time := w.functionals.time, shape := c • w.functionals.shape,
        reflectedCoeff := w.functionals.reflectedCoeff }) :
    (sec16ScaleShape w c hc0 hc1 hc hchart).flow = w.flow := rfl

omit [MeasurableSpace M] [BorelSpace M] in
@[simp]
lemma sec16ScaleShape_kernel {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 1 / (L.n : ℝ) < c * |w.functionals.shape L.tensor|)
    (hchart : IsChartResponseFunctionals X w.flow L.kind w.chart w.chart_smooth
      w.chart_immersion (L.cstar : ℝ) standardCutoffProfile
      { time := w.functionals.time, shape := c • w.functionals.shape,
        reflectedCoeff := w.functionals.reflectedCoeff }) :
    (sec16ScaleShape w c hc0 hc1 hc hchart).kernel = w.kernel := rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- Tying `MarkedWitness.functionals` to `w.chart` via `IsChartResponseFunctionals` blocks
rescaling `w.functionals.shape` by any `c ≠ 1` whenever a Lichnerowicz-heat solution exists
for a tensor on which `w.functionals.shape` is nonzero (in particular for `L.tensor`). -/
theorem sec16ScaleShape_forces_one {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w : MarkedWitness X L) (c : ℝ)
    (hchart : IsChartResponseFunctionals X w.flow L.kind w.chart w.chart_smooth
      w.chart_immersion (L.cstar : ℝ) standardCutoffProfile
      { time := w.functionals.time, shape := c • w.functionals.shape,
        reflectedCoeff := w.functionals.reflectedCoeff })
    {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (W : SolvesLichnerowiczHeatOn (M := M) w.flow)
    (hW0 : ∀ x : M, W.h 0 x = v.toTensor0SField x)
    (hv : w.functionals.shape v ≠ 0) :
    c = 1 :=
  isChartResponseFunctionals_scale_shape_eq_one
    w.func_is_chart_response hchart W hW0 hv


end WitnessScaling

section ResponseCounterexample

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

/-- With `MarkedWitness.functionals` tied to `w.chart` via `IsChartResponseFunctionals`,
scaling only `w0.functionals.shape` by any `c ≠ 1` is impossible once `L.tensor` admits a
Lichnerowicz-heat solution `W` on `w0.flow` (blocking the old constant-metric counterexample
to `PropMarkedResponseContinuityStatement`). -/
theorem sec16ScaleShape_blocked_for_response_of_solvesLichnerowiczHeat
    {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w0 : MarkedWitness X L)
    (W : SolvesLichnerowiczHeatOn (M := M) w0.flow)
    (hW0 : ∀ x : M, W.h 0 x = L.tensor.toTensor0SField x)
    (c : ℝ)
    (hchart : IsChartResponseFunctionals X w0.flow L.kind w0.chart w0.chart_smooth
      w0.chart_immersion (L.cstar : ℝ) standardCutoffProfile
      { time := w0.functionals.time, shape := c • w0.functionals.shape,
        reflectedCoeff := w0.functionals.reflectedCoeff }) :
    c = 1 := by
  have hnpos : (0 : ℝ) < (L.n : ℝ) := by exact_mod_cast L.n_pos
  have hv_ne : w0.functionals.shape L.tensor ≠ 0 := by
    intro h0
    have h := w0.response
    rw [h0, abs_zero] at h
    exact (not_lt_of_ge (div_pos one_pos hnpos).le) h
  exact sec16ScaleShape_forces_one w0 c hchart W hW0 hv_ne

end ResponseCounterexample


/-! ## Countability from discreteness -/

section Countability

/-- A subset of a second-countable `T1` space whose points are isolated in the subspace
topology is countable. -/
theorem countable_of_nhds_inter_singleton
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [T1Space Y]
    (S : Set Y) (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ∩ S = {x}) : S.Countable := by
  classical
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis Y
  have hchoice : ∀ x : S, ∃ i : ℕ, (x : Y) ∈ b i ∧ b i ∩ S = {(x : Y)} := by
    intro x
    obtain ⟨U, hU, hUS⟩ := h x x.2
    obtain ⟨t, ht, hxt, htU⟩ := hb.mem_nhds_iff.mp hU
    obtain ⟨i, hi⟩ := ht
    rw [← hi] at hxt htU
    refine ⟨i, hxt, ?_⟩
    apply Set.Subset.antisymm
    · intro y hy
      have hyU : y ∈ U ∩ S := ⟨htU hy.1, hy.2⟩
      simpa [hUS] using hyU
    · intro y hy
      rw [mem_singleton_iff] at hy
      subst y
      exact ⟨hxt, x.2⟩
  choose f hf_mem hf_inter using hchoice
  refine Set.countable_iff_exists_injective.mpr ⟨fun x => f x, ?_⟩
  intro x y hxy
  apply Subtype.ext
  have hx := hf_inter x
  have hx' : b (f y) ∩ S = {(x : Y)} := by
    simpa [hxy] using hx
  have hmem : (y : Y) ∈ b (f y) ∩ S := ⟨hf_mem y, y.2⟩
  rw [hx'] at hmem
  exact hmem.symm

/-- A subset of a second-countable metric space with a positive separation between distinct
points is countable. -/
theorem countable_of_pairwise_separated
    {Y : Type*} [PseudoMetricSpace Y] [SecondCountableTopology Y] [T1Space Y]
    (S : Set Y) (h : ∀ x ∈ S, ∃ ε > 0, ∀ y ∈ S, y ≠ x → ε ≤ dist x y) :
    S.Countable := by
  apply countable_of_nhds_inter_singleton S
  intro x hx
  obtain ⟨ε, hε, hsep⟩ := h x hx
  refine ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, ?_⟩
  ext y
  constructor
  · intro hy
    have hyS : y ∈ S := hy.2
    by_contra hyx
    have hdist := hsep y hyS hyx
    have hyball : dist x y < ε := by
      simpa [Metric.mem_ball, dist_comm] using hy.1
    exact (not_lt_of_ge hdist) hyball
  · intro hy
    rw [mem_singleton_iff] at hy
    subst y
    exact ⟨Metric.mem_ball_self hε, hx⟩

end Countability

/-! ## Closed-cover reduction -/

section ClosedCover

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The graph of a height over the kernel of a nonzero functional is the set where the
height at the projection equals the normalized coordinate along `n`. -/
lemma sec16Graph_eq (P : Y →ₗ[ℝ] ℝ) (n : Y) (φ : Y → ℝ)
    (hn : n ∉ LinearMap.ker P) :
    sec16Graph P n φ =
      {x : Y | φ (x - (P x / P n) • n) = P x / P n} := by
  have hPn : P n ≠ 0 := by
    intro h
    exact hn (by rwa [LinearMap.mem_ker])
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change φ ((z : Y) + φ (z : Y) • n -
        (P ((z : Y) + φ (z : Y) • n) / P n) • n) =
      P ((z : Y) + φ (z : Y) • n) / P n
    rw [map_add, map_smul, z.2, zero_add, smul_eq_mul]
    have harg : (z : Y) + φ (z : Y) • n -
        (φ (z : Y) * P n / P n) • n = (z : Y) := by
      rw [mul_div_cancel_right₀ (φ (z : Y)) hPn]
      abel
    rw [harg, mul_div_cancel_right₀ _ hPn]
  · intro hx
    let z : Y := x - (P x / P n) • n
    have hz : z ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker]
      dsimp [z]
      rw [map_sub, map_smul]
      rw [smul_eq_mul, div_mul_cancel₀ _ hPn, sub_self]
    refine ⟨⟨z, hz⟩, ?_⟩
    have hphi : φ z = P x / P n := hx
    have hmain : z + φ z • n = x := by
      rw [hphi]
      dsimp [z]
      abel
    simpa using hmain.symm

lemma sec16IsClosed_graph (P : Y →ₗ[ℝ] ℝ) (n : Y) (φ : Y → ℝ)
    (hP : Continuous P) (hφ : Continuous φ) (hn : n ∉ LinearMap.ker P) :
    IsClosed (sec16Graph P n φ) := by
  have hPn : P n ≠ 0 := by
    intro h
    exact hn (by rwa [LinearMap.mem_ker])
  have hproj : Continuous (fun x : Y => x - (P x / P n) • n) :=
    continuous_id.sub ((hP.div_const (P n)).smul continuous_const)
  rw [sec16Graph_eq P n φ hn]
  exact isClosed_eq (hφ.comp hproj) (hP.div_const (P n))

/-- Every affine line parallel to `n` meets the graph of a height over `ker P` in at most one
point, hence in a set of one-dimensional Lebesgue measure zero. -/
lemma sec16AffineLineNull_graph (P : Y →ₗ[ℝ] ℝ) (n : Y) (φ : Y → ℝ)
    (hn : n ∉ LinearMap.ker P) :
    sec16AffineLineNull (sec16Graph P n φ) n := by
  have hPn : P n ≠ 0 := by
    intro h
    exact hn (by rwa [LinearMap.mem_ker])
  intro a
  let z0 : Y := a - (P a / P n) • n
  have hsub : {t : ℝ | a + t • n ∈ sec16Graph P n φ} ⊆
      {φ z0 - P a / P n} := by
    intro t ht
    rw [sec16Graph_eq P n φ hn] at ht
    have harg : a + t • n - (P (a + t • n) / P n) • n = z0 := by
      rw [map_add, map_smul, smul_eq_mul]
      have hscalar : (P a + t * P n) / P n = P a / P n + t := by
        field_simp [hPn]
      rw [hscalar]
      dsimp [z0]
      module
    have ht' : φ (a + t • n - (P (a + t • n) / P n) • n) =
        P (a + t • n) / P n := ht
    have hval : φ z0 = P a / P n + t := by
      rw [harg] at ht'
      rw [map_add, map_smul, smul_eq_mul] at ht'
      have hscalar : (P a + t * P n) / P n = P a / P n + t := by
        field_simp [hPn]
      rw [hscalar] at ht'
      exact ht'
    have ht_eq : t = φ z0 - P a / P n := by linarith
    simp [ht_eq]
  exact measure_mono_null hsub (by simp)

/-- A countable cover by closed Lipschitz graphs gives `sec16UniformClosedCover`.  This is the
closed-cover reduction behind `prop:uniform-closed-cover`. -/
theorem sec16UniformClosedCover_of_graphCover
    (S : Set Y) (P : ℕ → Y →ₗ[ℝ] ℝ) (n : ℕ → Y) (φ : ℕ → Y → ℝ)
    (hPcont : ∀ j, Continuous (P j))
    (hn : ∀ j, n j ∉ LinearMap.ker (P j))
    (hφ : ∀ j, Continuous (φ j))
    (hcover : S ⊆ ⋃ j, sec16Graph (P j) (n j) (φ j)) :
    sec16UniformClosedCover S := by
  refine ⟨fun j => sec16Graph (P j) (n j) (φ j), n, ?_, hcover, ?_⟩
  · intro j
    exact sec16IsClosed_graph (P j) (n j) (φ j) (hPcont j) (hφ j) (hn j)
  · intro j
    refine ⟨?_, sec16AffineLineNull_graph (P j) (n j) (φ j) (hn j)⟩
    intro h
    exact hn j (by rw [h]; exact map_zero (P j))

end ClosedCover


/-! ## The abstract continuity core of `prop:marked-response-continuity` -/

section ResponseCore

theorem tendsto_abs_of_tendsto {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun i => |f i|) atTop (𝓝 |a|) :=
  h.abs

theorem abs_lower_bound_of_tendsto {f : ℕ → ℝ} {a c : ℝ}
    (h : Tendsto f atTop (𝓝 a)) (hc : ∀ i, c < |f i|) : c ≤ |a| :=
  le_of_tendsto_of_tendsto tendsto_const_nhds h.abs
    (Eventually.of_forall fun i => (hc i).le)

end ResponseCore

section ResponseFixed

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

/-- Pointwise consequences of `prop:marked-response-continuity`: assuming the two deep
two-chart convergences, the absolute value convergence, the uniform operator-norm bound and
the persistence of a strict lower bound are proved.  The two-chart limits themselves are
**not** proved here. -/
def PropMarkedResponseContinuityConsequences : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking (M := M) X)
    (w : MarkedWitness X L) (wi : ℕ → MarkedWitness X L)
    (v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
    Tendsto (fun i => tensorCNormSup L.background 0
        ((wi i).metric.toMetric.toSymmTensor02Field -
          w.metric.toMetric.toSymmTensor02Field)) atTop (𝓝 0) →
      Tendsto (fun i => (wi i).functionals.time v) atTop
        (𝓝 (w.functionals.time v)) →
      Tendsto (fun i => (wi i).functionals.shape v) atTop
        (𝓝 (w.functionals.shape v)) →
        Tendsto (fun i => |(wi i).functionals.shape v|) atTop
          (𝓝 |w.functionals.shape v|) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
          ∀ A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
          |(wi i).functionals.time A| ≤ C * tensorCNormSup L.background 0 A ∧
          |(wi i).functionals.shape A| ≤ C * tensorCNormSup L.background 0 A) ∧
        (∀ n : ℕ, (∀ i, 1 / ((n : ℝ) + 1) <
            |(wi i).functionals.shape v|) →
          1 / ((n : ℝ) + 1) ≤ |w.functionals.shape v|)

theorem propMarkedResponseContinuityConsequences :
    PropMarkedResponseContinuityConsequences (M := M) := by
  intro X L w wi v _hmetric _htime hshape
  refine ⟨hshape.abs, ?_, ?_⟩
  · refine ⟨(L.Creg : ℝ), ?_, ?_⟩
    · exact_mod_cast L.Creg_pos
    · intro i A
      exact ⟨by simpa [tensorCNormSup] using (wi i).regular.1 A,
        by simpa [tensorCNormSup] using (wi i).regular.2 A⟩
  · intro n hn
    exact abs_lower_bound_of_tendsto hshape hn

end ResponseFixed


/-! ## Fixed geometric forms of the two cover conclusions -/

section FixedCovers

/-- The fixed geometric content of `cor:line-replacements`: a countable cone-piece cover of
the nonvanishing shape set gives the Lipschitz graph cover, and a countable quadratic-fiber
cover of the nonvanishing time set gives the zero-`(k-1/2)`-Hausdorff-measure cover. -/
def Sec16LineReplacementsCoversStatement : Prop :=
  ∀ (k : ℕ) (Sshape Stime : Set (Fin k → ℝ)),
    1 ≤ k →
      (∃ (P : ℕ → (Fin k → ℝ) →ₗ[ℝ] ℝ) (e : ℕ → Fin k → ℝ) (C : ℕ → ℝ)
        (T : ℕ → Set (Fin k → ℝ)),
        (∀ j, P j (e j) = 1) ∧ (∀ j, 0 ≤ C j) ∧
        (∀ j, ∀ x ∈ T j, ∀ y ∈ T j,
          |P j x - P j y| ≤ C j * dist (sec16Proj (P j) (e j) x)
            (sec16Proj (P j) (e j) y)) ∧
        Sshape ⊆ ⋃ j, T j) →
      (∃ (P : ℕ → (Fin k → ℝ) →ₗ[ℝ] ℝ) (e : ℕ → Fin k → ℝ)
        (Z : ℕ → Set (Fin k → ℝ)) (a b : ℕ → ℝ)
        (f : ℕ → (Fin k → ℝ) → ℝ → ℝ),
        (∀ j, P j (e j) = 1) ∧ (∀ j, IsCompact (Z j)) ∧
        (∀ j, Z j ⊆ LinearMap.ker (P j)) ∧ (∀ j, a j ≤ b j) ∧
        (∀ j, ∃ C : ℝ, ∀ z ∈ Z j, ∀ y ∈ Icc (a j) (b j),
          ∀ z' ∈ Z j, ∀ y' ∈ Icc (a j) (b j),
            |f j z y - f j z' y'| ≤ C * (dist z z' + (y - y') ^ 2)) ∧
        Stime ⊆ ⋃ j, {x : Fin k → ℝ | ∃ z ∈ Z j, ∃ y ∈ Icc (a j) (b j),
          x = z + f j z y • e j}) →
        sec16LipschitzGraphCover k Sshape ∧
          sec16HausdorffNullCover ((k : ℝ) - 1 / 2) Stime

theorem sec16LineReplacementsCovers : Sec16LineReplacementsCoversStatement := by
  intro k Sshape Stime hk hcone hquad
  constructor
  · obtain ⟨P, e, C, T, hPe, hC, hcone', hcover⟩ := hcone
    exact sec16LipschitzGraphCover_of_conePieces Sshape P e hPe C hC T hcone' hcover
  · obtain ⟨P, e, Z, a, b, f, hPe, hZ, hZker, hab, hquad', hcover⟩ := hquad
    exact sec16HausdorffNullCover_of_quadraticPieces hk P e hPe Z hZ hZker a b hab
      f hquad' Stime hcover

/-- The countable-discrete core of `cor:fixed-flow-cubic-endpoints`: a set in a
second-countable space whose points are isolated in the subspace topology is countable. -/
def Sec16CountableDiscreteStatement : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] [T1Space Y]
    (S : Set Y), (∀ p ∈ S, ∃ U ∈ 𝓝 p, U ∩ S = {p}) → S.Countable

theorem sec16CountableDiscrete : Sec16CountableDiscreteStatement := by
  intro Y _ _ _ S h
  exact countable_of_nhds_inter_singleton S h

/-- Closed-cover reduction of `prop:uniform-closed-cover`: a countable cover by closed
continuous graphs over kernels of nonzero functionals gives the uniform closed cover.  This
does **not** construct those graphs from the two-flow estimate. -/
def Sec16UniformClosedCoverReduction : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Set Y)
    (P : ℕ → Y →ₗ[ℝ] ℝ) (n : ℕ → Y) (φ : ℕ → Y → ℝ),
    (∀ j, Continuous (P j)) →
      (∀ j, n j ∉ LinearMap.ker (P j)) →
      (∀ j, Continuous (φ j)) →
      S ⊆ ⋃ j, sec16Graph (P j) (n j) (φ j) →
        sec16UniformClosedCover S

theorem sec16UniformClosedCoverReduction : Sec16UniformClosedCoverReduction := by
  intro Y _ _ S P n φ hP hn hφ hcover
  exact sec16UniformClosedCover_of_graphCover S P n φ hP hn hφ hcover

end FixedCovers


/-! ## Multiplicity of the cubic-endpoint encoding -/

section CubicCounterexample

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

/-- With `MarkedWitness.functionals` tied to `w.chart` via `IsChartResponseFunctionals`, any
`MarkedWitness` with the same flow and chart whose `shape` functional is `c • w0.functionals.shape`
must have `c = 1` whenever `L.tensor` admits a Lichnerowicz-heat solution `W` (blocking the
continuum-scaling counterexample to `CorFixedFlowCubicEndpointsStatement`). -/
theorem sec16ScaleShape_blocked_for_cubic_of_solvesLichnerowiczHeat
    {X : CylinderExponents}
    {L : Marking (M := M) X}
    (w0 w' : MarkedWitness X L)
    (hflow : w'.flow = w0.flow)
    (hchart_eq : w'.chart = w0.chart)
    (W : SolvesLichnerowiczHeatOn (M := M) w0.flow)
    (hW0 : ∀ x : M, W.h 0 x = L.tensor.toTensor0SField x)
    (c : ℝ)
    (hscale : w'.functionals.shape L.tensor = c * w0.functionals.shape L.tensor) :
    c = 1 := by
  have hcpos : (0 : ℝ) < (L.cstar : ℝ) := by exact_mod_cast L.bounds_pos.1
  have hJpos : (0 : ℝ) < (L.J : ℝ) := by
    by_contra hle
    push Not at hle
    have hJ0 : (L.J : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    have hrad := L.cond_radius
    have hm : X.m ≠ 0 := by have := X.m_ge_two; omega
    rw [hJ0, zero_pow hm, mul_zero] at hrad
    linarith
  have hnpos : (0 : ℝ) < (L.n : ℝ) := by exact_mod_cast L.n_pos
  have hv_ne : w0.functionals.shape L.tensor ≠ 0 := by
    intro h0
    have h := w0.response
    rw [h0, abs_zero] at h
    exact (not_lt_of_ge (div_pos one_pos hnpos).le) h
  have aux : ∀ S' F' hF' hinj' func',
      IsChartResponseFunctionals X S' L.kind F' hF' hinj' (L.cstar : ℝ) standardCutoffProfile
        func' →
      S' = w0.flow → F' = w0.chart →
      func'.shape L.tensor = w0.functionals.shape L.tensor := by
    intro S' F' hF' hinj' func' hresp' hS hF
    subst hS hF
    exact (isChartResponseFunctionals_unique_of_solvesLichnerowiczHeat
      hresp' w0.func_is_chart_response W hW0).2.1
  have hshape_eq : w'.functionals.shape L.tensor = w0.functionals.shape L.tensor :=
    aux w'.flow w'.chart w'.chart_smooth w'.chart_immersion w'.functionals
      w'.func_is_chart_response hflow hchart_eq
  rw [hscale] at hshape_eq
  have hmul : (c - 1) * w0.functionals.shape L.tensor = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hc1 | hv0
  · linarith
  · exact absurd hv0 hv_ne


/-- The set of initial metrics carrying a marked witness with nonzero cubic coefficient.
This is the metric quotient of the endpoint set of `cor:fixed-flow-cubic-endpoints`. -/
def sec16CubicMetricSet {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    (X : CylinderExponents)
    (L : Marking (M := M) X) :
    Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  {g | ∃ w : MarkedWitness X L, w.metric = g ∧ sec16CubicCoeffAt w L.J ≠ 0}

/-- Fixed form of `cor:fixed-flow-cubic-endpoints` on the metric quotient: if the initial
metrics with a nonzero-cubic endpoint are isolated in the `C^∞` topology, they are countable.
The missing geometric input is exactly the `c(w_j) y_j → 0` separation argument that proves
this discreteness. -/
def Sec16CubicEndpointsFromMetricIsolation {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [SecondCountableTopology (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)] : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking (M := M) X),
    (∀ g ∈ sec16CubicMetricSet X L,
      ∃ U ∈ 𝓝 g, U ∩ sec16CubicMetricSet X L = {g}) →
      (sec16CubicMetricSet X L).Countable

theorem sec16CubicEndpointsFromMetricIsolation {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [SecondCountableTopology (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)] :
    Sec16CubicEndpointsFromMetricIsolation (M := M) := by
  intro X L h
  exact countable_of_nhds_inter_singleton (sec16CubicMetricSet X L) h

end CubicCounterexample


/-! ## The fixed form of `cor:line-replacements` -/

section LineReplacementsFaithful

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

/-- A faithful conditional form of `cor:line-replacements` that preserves the manuscript's
reflected/signed/cubic split and the response-detection condition.  The nonzero scalar
`dDetect u` is the derivative of `Λ_{G(u)/T(u)}` applied to `G` along `e`, i.e. the Lean form
of `Λ_{G(p)/T_p} ∘ DG_p ≠ 0`; the first set keeps only reflected endpoints or signed
endpoints with nonzero cubic coefficient, and the second set is the detected signed
endpoints, not the nonzero time functional.  The two
geometric covers remain explicit hypotheses: the missing analytic step is their derivation
from `CorOriginalSecantsStatement`. -/
def Sec16LineReplacementsFromCoverHypotheses : Prop :=
  ∀ (k : ℕ) (Ω : Set (Fin k → ℝ))
    (G : (Fin k → ℝ) → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (X : CylinderExponents)
    (L : Marking (M := M) X)
    (w w' : (Fin k → ℝ) → MarkedWitness X L) (γ : (Fin k → ℝ) → ℝ)
    (e : Fin k → ℝ) (dShape dTime dDetect : (Fin k → ℝ) → ℝ),
    1 ≤ k → IsOpen Ω → Continuous G → e ≠ 0 →
      (∀ u ∈ Ω, (w u).metric = G u) → (∀ u ∈ Ω, 0 < γ u) →
      (∀ u ∈ Ω, 0 < (w u).T) →
      (∀ u ∈ Ω, FastHasCylindricalTangent X (w u).flow (w u).kernel (w u).terminal) →
      (∀ u ∈ Ω,
        HasDerivAt (fun t : ℝ => sec16Shape (w (u + t • e)) (w' (u + t • e))
          (γ (u + t • e))) (dShape u) 0) →
      (∀ u ∈ Ω,
        HasDerivAt (fun t : ℝ => sec16TimeDiff (w (u + t • e)) (w' (u + t • e)))
          (dTime u) 0) →
      (∀ u ∈ Ω,
        HasDerivAt (fun t : ℝ => (w u).functionals.shape
          ((G (u + t • e)).toSymmTensor02Field)) (dDetect u) 0) →
      (∃ (P : ℕ → (Fin k → ℝ) →ₗ[ℝ] ℝ) (e' : ℕ → Fin k → ℝ) (C : ℕ → ℝ)
        (T : ℕ → Set (Fin k → ℝ)),
        (∀ j, P j (e' j) = 1) ∧ (∀ j, 0 ≤ C j) ∧
        (∀ j, ∀ x ∈ T j, ∀ y ∈ T j,
          |P j x - P j y| ≤ C j * dist (sec16Proj (P j) (e' j) x)
            (sec16Proj (P j) (e' j) y)) ∧
        {u : Fin k → ℝ | u ∈ Ω ∧ dDetect u ≠ 0 ∧
          (L.kind.isReflected ∨ sec16CubicCoeffAt (w u) L.J ≠ 0)} ⊆ ⋃ j, T j) →
      (∃ (P : ℕ → (Fin k → ℝ) →ₗ[ℝ] ℝ) (e' : ℕ → Fin k → ℝ)
        (Z : ℕ → Set (Fin k → ℝ)) (a b : ℕ → ℝ)
        (f : ℕ → (Fin k → ℝ) → ℝ → ℝ),
        (∀ j, P j (e' j) = 1) ∧ (∀ j, IsCompact (Z j)) ∧
        (∀ j, Z j ⊆ LinearMap.ker (P j)) ∧ (∀ j, a j ≤ b j) ∧
        (∀ j, ∃ C : ℝ, ∀ z ∈ Z j, ∀ y ∈ Icc (a j) (b j),
          ∀ z' ∈ Z j, ∀ y' ∈ Icc (a j) (b j),
            |f j z y - f j z' y'| ≤ C * (dist z z' + (y - y') ^ 2)) ∧
        {u : Fin k → ℝ | u ∈ Ω ∧ ¬ L.kind.isReflected ∧ dDetect u ≠ 0} ⊆
          ⋃ j, {x : Fin k → ℝ | ∃ z ∈ Z j, ∃ y ∈ Icc (a j) (b j),
            x = z + f j z y • e' j}) →
        sec16LipschitzGraphCover k
          {u : Fin k → ℝ | u ∈ Ω ∧ dDetect u ≠ 0 ∧
            (L.kind.isReflected ∨ sec16CubicCoeffAt (w u) L.J ≠ 0)} ∧
          sec16HausdorffNullCover ((k : ℝ) - 1 / 2)
            {u : Fin k → ℝ | u ∈ Ω ∧ ¬ L.kind.isReflected ∧ dDetect u ≠ 0}

theorem sec16LineReplacementsFromCoverHypotheses :
    Sec16LineReplacementsFromCoverHypotheses (M := M) := by
  intro k Ω G X L w w' γ e dShape dTime dDetect hk _hΩ _hG _he _hm _hγ _hT _hfast
    _hshape _htime _hdetect hcone hquad
  exact sec16LineReplacementsCovers k _ _ hk hcone hquad

end LineReplacementsFaithful

end GenericTypeI
