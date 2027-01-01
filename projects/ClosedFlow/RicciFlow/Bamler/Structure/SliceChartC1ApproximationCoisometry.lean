/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # A chart derivative of almost orthonormal scalars is near a coisometry

Pointwise linear algebra for `SliceChartC1ApproximationStatement`. Let `b` be a
symmetric bilinear form on `ℝ⁴` and `T` a linear map which is `(1 ± τ)`
isometric from the Euclidean norm to `b`. If two vectors `G 0, G 1` are
`τ`-orthonormal for `b`, then the map `u ↦ (b (G i) (T u))ᵢ` is within
`25 √τ` of a coisometry `ℝ⁴ → ℝ²`. The proof represents the two functionals by
Euclidean rows, shows that the rows are `5 √τ`-orthonormal, and applies two
steps of Gram-Schmidt.
-/
set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
namespace RicciFlow.Bamler.Structure

/-- Polarization bound for a symmetric form pulled back by a map that is almost
isometric on the diagonal. -/
theorem abs_bilin_comp_sub_inner_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : F →L[ℝ] F →L[ℝ] ℝ) (T : F →L[ℝ] F)
    (hsymm : ∀ u w, b u w = b w u) {τ : ℝ}
    (hτ : ∀ z, |b (T z) (T z) - ‖z‖ ^ 2| ≤ τ * ‖z‖ ^ 2) (a d : F) :
    |b (T a) (T d) - ⟪a, d⟫| ≤ τ * (‖a‖ ^ 2 + ‖d‖ ^ 2) / 2 := by
  have h1 := hτ (a + d)
  have h2 := hτ (a - d)
  have e1 : b (T (a + d)) (T (a + d)) = b (T a) (T a) + 2 * b (T a) (T d) +
      b (T d) (T d) := by
    simp only [map_add, add_apply, hsymm (T d) (T a)]
    ring
  have e2 : b (T (a - d)) (T (a - d)) = b (T a) (T a) - 2 * b (T a) (T d) +
      b (T d) (T d) := by
    simp only [map_sub, sub_apply, hsymm (T d) (T a)]
    ring
  rw [e1, norm_add_sq_real] at h1
  rw [e2, norm_sub_sq_real] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A nonnegative number whose square is within `s` of `1` is itself within
`s` of `1`. -/
theorem abs_sub_one_le_of_abs_sq_sub_one_le {a s : ℝ} (ha : 0 ≤ a)
    (h : |a ^ 2 - 1| ≤ s) : |a - 1| ≤ s := by
  rw [abs_le] at h ⊢
  constructor <;> nlinarith

/-- Distance from a nonzero vector to its normalization. -/
theorem norm_inv_norm_smul_sub_self {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x : F) (hx : 0 < ‖x‖) :
    ‖‖x‖⁻¹ • x - x‖ = |1 - ‖x‖| := by
  have e : ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x := by rw [sub_smul, one_smul]
  rw [e, norm_smul, Real.norm_eq_abs, ← abs_of_pos hx, ← abs_mul, abs_of_pos hx]
  congr 1
  field_simp

/-- Normalization gives a unit vector. -/
theorem norm_inv_norm_smul_self {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x : F) (hx : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']

/-- Removing the component along a unit vector. -/
theorem norm_sub_inner_smul_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x w : F) (hw : ⟪w, w⟫ = 1) : ‖x - ⟪w, x⟫ • w‖ ^ 2 = ‖x‖ ^ 2 - ⟪w, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hw]
  rw [real_inner_comm w x]
  ring

/-- The component along a unit vector has been removed. -/
theorem inner_sub_inner_smul_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x w : F) (hw : ⟪w, w⟫ = 1) : ⟪w, x - ⟪w, x⟫ • w⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, hw]
  ring

/-- Two `σ`-orthonormal vectors in a real inner product space are within
`σ` and `4σ` of an orthonormal pair, for `σ ≤ 1/8`. -/
theorem exists_orthonormal_near_of_almost_orthonormal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (r : Fin 2 → F) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 8)
    (hr : ∀ i j, |⟪r i, r j⟫ - if i = j then 1 else 0| ≤ σ) :
    ∃ w : Fin 2 → F, Orthonormal ℝ w ∧ ‖r 0 - w 0‖ ≤ σ ∧ ‖r 1 - w 1‖ ≤ 4 * σ := by
  have h00 := hr 0 0
  have h11 := hr 1 1
  have h01 := hr 0 1
  simp only [ite_true, Fin.isValue, zero_ne_one, ite_false, sub_zero,
    real_inner_self_eq_norm_sq] at h00 h11 h01
  set a := ‖r 0‖ with ha_def
  have ha1 := abs_sub_one_le_of_abs_sq_sub_one_le (norm_nonneg _) h00
  have ha0 : 0 < a := by rw [abs_le] at ha1; linarith
  set w0 := a⁻¹ • r 0 with hw0
  have hw0n : ‖w0‖ = 1 := norm_inv_norm_smul_self _ ha0
  have hw0d : ‖r 0 - w0‖ ≤ σ := by
    rw [norm_sub_rev, hw0, norm_inv_norm_smul_sub_self _ ha0, abs_sub_comm]
    exact ha1
  set c := ⟪w0, r 1⟫ with hc
  have hcabs : |c| ≤ 2 * σ := by
    have hai : a⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ ha0 (by norm_num)]
      rw [abs_le] at ha1
      linarith
    rw [hc, hw0, real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr ha0)]
    exact mul_le_mul hai h01 (abs_nonneg _) (by norm_num)
  set p := r 1 - c • w0 with hp
  have hw0w0 : ⟪w0, w0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw0n, one_pow]
  have hp2 : ‖p‖ ^ 2 = ‖r 1‖ ^ 2 - c ^ 2 := norm_sub_inner_smul_sq _ _ hw0w0
  have hp1 : |‖p‖ ^ 2 - 1| ≤ 2 * σ := by
    rw [hp2]
    have hc2 : c ^ 2 ≤ 4 * σ ^ 2 := by
      have := sq_abs c
      nlinarith [abs_nonneg c]
    rw [abs_le] at h11 ⊢
    constructor <;> nlinarith
  have hb1 := abs_sub_one_le_of_abs_sq_sub_one_le (norm_nonneg _) hp1
  have hb0 : 0 < ‖p‖ := by rw [abs_le] at hb1; linarith
  set w1 := ‖p‖⁻¹ • p with hw1
  have hw1n : ‖w1‖ = 1 := norm_inv_norm_smul_self _ hb0
  have hw0p : ⟪w0, p⟫ = 0 := inner_sub_inner_smul_eq_zero _ _ hw0w0
  have hw01 : ⟪w0, w1⟫ = 0 := by rw [hw1, real_inner_smul_right, hw0p, mul_zero]
  have hw1d : ‖r 1 - w1‖ ≤ 4 * σ := by
    have e : r 1 - w1 = (p - w1) + c • w0 := by rw [hp]; abel
    rw [e]
    calc ‖(p - w1) + c • w0‖ ≤ ‖p - w1‖ + ‖c • w0‖ := norm_add_le _ _
      _ = |1 - ‖p‖| + |c| := by
          rw [norm_sub_rev, hw1, norm_inv_norm_smul_sub_self _ hb0, norm_smul, hw0n,
            mul_one, Real.norm_eq_abs]
      _ ≤ 2 * σ + 2 * σ := by
          gcongr
          rw [abs_sub_comm]
          exact hb1
      _ = 4 * σ := by ring
  refine ⟨![w0, w1], ?_, by simpa using hw0d, by simpa using hw1d⟩
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using hw0w0
  · simpa using hw01
  · simpa [real_inner_comm] using hw01
  · simp [hw1n]

/-- An isometric embedding of `ℝ²` built from an orthonormal pair. -/
theorem exists_coisometry_of_orthonormal (w : Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hw : Orthonormal ℝ w) :
    ∃ Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, ‖ContinuousLinearMap.adjoint Lc v‖ = ‖v‖) ∧ ∀ u i, Lc u i = ⟪w i, u⟫ := by
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ∑ i, (EuclideanSpace.proj i).smulRight (w i)
  have hι : ∀ v, ι v = ∑ i, v i • w i := by
    intro v
    simp [ι]
  refine ⟨ContinuousLinearMap.adjoint ι, fun v => ?_, fun u i => ?_⟩
  · rw [ContinuousLinearMap.adjoint_adjoint, hι]
    have h2 : ‖∑ i, v i • w i‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hw.inner_sum, EuclideanSpace.real_norm_sq_eq]
      simp [sq]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  · have h := ContinuousLinearMap.adjoint_inner_right ι (EuclideanSpace.single i 1) u
    rw [EuclideanSpace.inner_single_left, hι] at h
    simpa [PiLp.single_apply] using h

/-- **Coisometry near an almost orthonormal chart derivative.** If `T` is
`(1 ± τ)`-isometric from the Euclidean norm to the symmetric form `b`, and
`G 0, G 1` are `τ`-orthonormal for `b`, then `u ↦ (b (G i) (T u))ᵢ` is within
`25 √τ` of a coisometry, for `τ ≤ 1/1600`. -/
theorem exists_coisometry_near_of_gram
    (b : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (G : Fin 2 → EuclideanSpace ℝ (Fin 4)) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 1600)
    (hsymm : ∀ u w, b u w = b w u)
    (hT : ∀ u, (1 - τ) * ‖u‖ ^ 2 ≤ b (T u) (T u) ∧ b (T u) (T u) ≤ (1 + τ) * ‖u‖ ^ 2)
    (hG : ∀ i j, |b (G i) (G j) - if i = j then 1 else 0| ≤ τ) :
    ∃ Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, ‖ContinuousLinearMap.adjoint Lc v‖ = ‖v‖) ∧
      ∀ u, ‖WithLp.toLp 2 (fun i => b (G i) (T u)) - Lc u‖ ≤ 25 * Real.sqrt τ * ‖u‖ := by
  set δ := Real.sqrt τ with hδ
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδsq : δ ^ 2 = τ := Real.sq_sqrt hτ0
  have hδ1 : δ ≤ 1 / 40 := by nlinarith
  -- `T` is invertible
  have hinj : Function.Injective T := by
    intro u w huw
    have h := (hT (u - w)).1
    rw [map_sub, huw, sub_self, map_zero] at h
    have h0 : ‖u - w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u - w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := (T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4)))).mp hinj
  choose u hu using fun i => hsurj (G i)
  have hQ : ∀ z, |b (T z) (T z) - ‖z‖ ^ 2| ≤ τ * ‖z‖ ^ 2 := by
    intro z
    rw [abs_le]
    constructor <;> linarith [(hT z).1, (hT z).2]
  -- Euclidean rows of the two functionals
  let r : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun i =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm ((b (G i)).comp T)
  have hr : ∀ i w, ⟪r i, w⟫ = b (G i) (T w) := by
    intro i w
    simp [r, InnerProductSpace.toDual_symm_apply]
  have hu2 : ∀ i, ‖u i‖ ^ 2 ≤ 2 := by
    intro i
    have h1 := (hT (u i)).1
    have h2 := hG i i
    rw [hu i] at h1
    simp only [↓reduceIte] at h2
    rw [abs_le] at h2
    nlinarith [sq_nonneg ‖u i‖]
  have hun : ∀ i, ‖u i‖ ≤ 3 / 2 := fun i => by nlinarith [hu2 i, norm_nonneg (u i)]
  have hd2 : ∀ i, ‖r i - u i‖ ^ 2 ≤ τ * ‖u i‖ ^ 2 := by
    intro i
    have h := abs_bilin_comp_sub_inner_le b T hsymm hQ (u i) (r i - u i)
    have e : ‖r i - u i‖ ^ 2 = b (T (u i)) (T (r i - u i)) - ⟪u i, r i - u i⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, hr, hu i]
    rw [← e, abs_le] at h
    nlinarith [sq_nonneg ‖u i‖, sq_nonneg ‖r i - u i‖]
  have hdn : ∀ i, ‖r i - u i‖ ≤ 2 * δ := by
    intro i
    have h : ‖r i - u i‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      nlinarith [hd2 i, hu2 i, sq_nonneg ‖u i‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h
  have hrn : ∀ i, ‖r i‖ ≤ 2 := by
    intro i
    calc ‖r i‖ = ‖u i + (r i - u i)‖ := by rw [add_sub_cancel]
      _ ≤ ‖u i‖ + ‖r i - u i‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [hun i, hdn i]
  have hσ : ∀ i j, |⟪r i, r j⟫ - if i = j then 1 else 0| ≤ 5 * δ := by
    intro i j
    have e : ⟪r i, r j⟫ = b (G i) (G j) + ⟪r i, r j - u j⟫ := by
      rw [inner_sub_right, hr i (u j), hu j]
      ring
    have hcs : |⟪r i, r j - u j⟫| ≤ 4 * δ := by
      calc |⟪r i, r j - u j⟫| ≤ ‖r i‖ * ‖r j - u j‖ := abs_real_inner_le_norm _ _
        _ ≤ 2 * (2 * δ) := by
            gcongr
            · exact hrn i
            · exact hdn j
        _ = 4 * δ := by ring
    have hτδ : τ ≤ δ := by nlinarith
    rw [e]
    calc |b (G i) (G j) + ⟪r i, r j - u j⟫ - if i = j then 1 else 0|
        = |(b (G i) (G j) - if i = j then 1 else 0) + ⟪r i, r j - u j⟫| := by ring_nf
      _ ≤ |b (G i) (G j) - if i = j then 1 else 0| + |⟪r i, r j - u j⟫| := abs_add_le _ _
      _ ≤ 5 * δ := by linarith [hG i j]
  obtain ⟨w, hw, hw0, hw1⟩ :=
    exists_orthonormal_near_of_almost_orthonormal r (by positivity) (by linarith) hσ
  obtain ⟨Lc, hLc, hLcw⟩ := exists_coisometry_of_orthonormal w hw
  refine ⟨Lc, hLc, fun z => ?_⟩
  set D := WithLp.toLp 2 (fun i => b (G i) (T z)) - Lc z with hD
  have hDi : ∀ i, D i = ⟪r i - w i, z⟫ := by
    intro i
    rw [hD, inner_sub_left, hr, ← hLcw]
    rfl
  have hc0 : |D 0| ≤ 5 * δ * ‖z‖ := by
    rw [hDi]
    calc |⟪r 0 - w 0, z⟫| ≤ ‖r 0 - w 0‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ 5 * δ * ‖z‖ := by gcongr
  have hc1 : |D 1| ≤ 20 * δ * ‖z‖ := by
    rw [hDi]
    calc |⟪r 1 - w 1, z⟫| ≤ ‖r 1 - w 1‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ 4 * (5 * δ) * ‖z‖ := by gcongr
      _ = 20 * δ * ‖z‖ := by ring
  have h2 : ‖D‖ ^ 2 ≤ (25 * δ * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have a0 := sq_abs (D 0)
    have a1 := sq_abs (D 1)
    have hz : 0 ≤ δ * ‖z‖ := by positivity
    nlinarith [abs_nonneg (D 0), abs_nonneg (D 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

end RicciFlow.Bamler.Structure
