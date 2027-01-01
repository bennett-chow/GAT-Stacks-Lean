/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Distance along the image of a segment, and uniform bounds of bilinear forms

Three generic tools for equicontinuity of maps with uniformly bounded pulled-back metrics.

* `riemannianEDistOf_le_of_pullbackMetric_segment`: if `f` is `C¹` on an open set containing the
  segment `[p, q]` and `f^* g (q - p, q - p) ≤ Λ |q - p|²` along it, then
  `d_g(f p, f q) ≤ √Λ |q - p|` (the length of the image of the segment).
* `bilin_apply_self_le_of_unit`: a bound `P u u ≤ Λ` on the unit ball gives `P v v ≤ Λ |v|²`.
* `continuousOn_bilin_of_basis`: a bilinear-form-valued function is continuous on a set as
  soon as its entries on a basis are.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

section Segment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The image of a segment under a map with bounded pulled-back metric.** If `f` is `C¹` on an
open set containing the segment `[p, q]` and `f^* g (q - p, q - p) ≤ Λ |q - p|²` along it, then
`d_g(f p, f q) ≤ √Λ |q - p|`. -/
theorem riemannianEDistOf_le_of_pullbackMetric_segment (g : SmoothRiemannianMetric I M)
    {f : V → M} {U : Set V} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, V) I 1 f U) {p q : V}
    (hseg : segment ℝ p q ⊆ U) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hb : ∀ z ∈ segment ℝ p q,
      pullbackMetricCoefficients g f z (q - p) (q - p) ≤ Λ * ‖q - p‖ ^ 2) :
    riemannianEDistOf g (f p) (f q) ≤ ENNReal.ofReal (Real.sqrt Λ * ‖q - p‖) := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) p q
  have hη : Icc (0 : ℝ) 1 ⊆ ⇑η ⁻¹' segment ℝ p q := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact subset_rfl
  have η_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) 1 η (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (f ∘ η) (Icc 0 1) := (hf.mono hseg).comp η_smooth hη
  have h1 := edistOf_le_metricPathELength g zero_le_one hγ
  have h0 : (f ∘ η) 0 = f p := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  have h1' : (f ∘ η) 1 = f q := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  rw [h0, h1'] at h1
  refine h1.trans ?_
  rw [metricPathELength_eq]
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (g.inner ((f ∘ η) t) (mfderiv 𝓘(ℝ, ℝ) I (f ∘ η) t 1)
        (mfderiv 𝓘(ℝ, ℝ) I (f ∘ η) t 1))) ≤ ENNReal.ofReal (Real.sqrt Λ * ‖q - p‖) := by
    intro t ht
    have hti : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hzU : η t ∈ U := hseg (hη hti)
    have hfd : MDifferentiableAt 𝓘(ℝ, V) I f (η t) :=
      ((hf (η t) hzU).contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt one_ne_zero
    have hηd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) η t :=
      mdifferentiableAt_iff_differentiableAt.2 (ContinuousAffineMap.differentiableAt _)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I (f ∘ η) t =
        (mfderiv 𝓘(ℝ, V) I f (η t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) η t) :=
      mfderiv_comp (x := t) hfd hηd
    have hη1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) η t 1 = q - p := by
      rw [mfderiv_eq_fderiv]
      exact (show q - p = fderiv ℝ (ContinuousAffineMap.lineMap (R := ℝ) p q) t 1 by
        simp).symm
    rw [hcomp, ContinuousLinearMap.comp_apply, hη1]
    have hb' := hb (η t) (hη hti)
    rw [pullbackMetricCoefficients_apply] at hb'
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_sq (norm_nonneg (q - p)), ← Real.sqrt_mul hΛ]
    exact Real.sqrt_le_sqrt hb'
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (Real.sqrt Λ * ‖q - p‖))
    measurableSet_Ioo ?_).trans ?_
  · intro t ht
    exact hconst t ht
  · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

end Segment

section Bilinear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **From the unit ball to all vectors.** If `P u u ≤ Λ` for `‖u‖ ≤ 1`, then
`P v v ≤ Λ ‖v‖²` for every `v`. -/
theorem bilin_apply_self_le_of_unit (P : V →L[ℝ] V →L[ℝ] ℝ) {Λ : ℝ}
    (h : ∀ u : V, ‖u‖ ≤ 1 → P u u ≤ Λ) (v : V) : P v v ≤ Λ * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hs : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨v₁, hv₁, hvv⟩ : ∃ v₁ : V, ‖v₁‖ = 1 ∧ v = ‖v‖ • v₁ :=
    ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne'], by
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
  have hP : P v v = ‖v‖ ^ 2 * P v₁ v₁ := by
    conv_lhs => rw [hvv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hP, mul_comm Λ]
  exact mul_le_mul_of_nonneg_left (h v₁ hv₁.le) (by positivity)

/-- **Expansion of a bilinear form in a basis.** -/
theorem bilin_apply_eq_sum_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (P : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    P v w = ∑ i, ∑ j, (b.repr v i * b.repr w j) * P (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Continuity of a bilinear-form-valued function from its basis entries.** -/
theorem continuousOn_bilin_of_basis [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ V) {G : X → V →L[ℝ] V →L[ℝ] ℝ} {S : Set X}
    (h : ∀ i j, ContinuousOn (fun x => G x (b i) (b j)) S) : ContinuousOn G S := by
  have : Fintype ι := Fintype.ofFinite ι
  refine continuousOn_clm_apply.2 fun v => continuousOn_clm_apply.2 fun w => ?_
  have he : (fun x => G x v w) =
      fun x => ∑ i, ∑ j, (b.repr v i * b.repr w j) * G x (b i) (b j) :=
    funext fun x => bilin_apply_eq_sum_basis b (G x) v w
  rw [he]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul (h i j)

end Bilinear

end RicciFlow.Analysis.Manifold
