/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGaussianHeat
import RicciFlow.VolumeDichotomy.TangentProductConcentration
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling

/-! Actual L² split slices and their Gaussian laws under spatial rescaling.
Only existing split realizations are transported; no product evolution is built. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- The actual L² product of two metric isometric equivalences. -/
def tangentWithLpProdIsometryEquiv
    {X X' Z Z' : Type*} [MetricSpace X] [MetricSpace X'] [MetricSpace Z] [MetricSpace Z']
    (e : X ≃ᵢ X') (f : Z ≃ᵢ Z') : WithLp 2 (X × Z) ≃ᵢ WithLp 2 (X' × Z') where
  toEquiv := (WithLp.equiv 2 (X × Z)).trans
    ((Equiv.prodCongr e.toEquiv f.toEquiv).trans (WithLp.equiv 2 (X' × Z')).symm)
  isometry_toFun := Isometry.withLpProdMap (p := 2) e.isometry f.isometry

/-- Rescaling both factors gives exactly the rescaled L² product metric. -/
def tangentScaledProductIsometry (c : ℝ≥0) [NeZero c]
    (X Z : Type*) [MetricSpace X] [MetricSpace Z] :
    ScaledMetric c (WithLp 2 (X × Z)) ≃ᵢ
      WithLp 2 (ScaledMetric c X × ScaledMetric c Z) where
  toFun p := WithLp.toLp 2 (ScaledMetric.mk p.val.fst, ScaledMetric.mk p.val.snd)
  invFun p := ScaledMetric.mk (WithLp.toLp 2 (p.fst.val, p.snd.val))
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := by
    intro p q
    apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
    simp only [ENNReal.rpow_two, MeasureTheory.WithLp.edist_sq_prod,
      WithLp.fst, WithLp.snd, ScaledMetric.edist_def]
    simp only [mul_pow]
    rw [← mul_add]
    congr 1
    simpa only [WithLp.fst, WithLp.snd] using
      (MeasureTheory.WithLp.edist_sq_prod p.val q.val).symm

/-- The real coordinate of a rescaled line is multiplication by its distance
scale, an actual surjective metric isometry. -/
def tangentScaledRealIsometry (c : ℝ≥0) [NeZero c] : ScaledMetric c ℝ ≃ᵢ ℝ where
  toFun x := (c : ℝ) * x.val
  invFun y := ScaledMetric.mk ((c : ℝ)⁻¹ * y)
  left_inv x := by
    apply ScaledMetric.ext
    change (c : ℝ)⁻¹ * ((c : ℝ) * x.val) = x.val
    rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr (NeZero.ne c)), one_mul]
  right_inv y := by
    change (c : ℝ) * ((c : ℝ)⁻¹ * y) = y
    rw [← mul_assoc, mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr (NeZero.ne c)), one_mul]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    simp only [ScaledMetric.dist_def, Real.dist_eq, ← mul_sub, abs_mul]
    rw [abs_of_nonneg (NNReal.coe_nonneg c)]

/-- A split slice X×₂ℝ stays split after rescaling, with the line expressed in
its genuine real distance coordinate. -/
def tangentScaledProductRealIsometry (c : ℝ≥0) [NeZero c]
    (X : Type*) [MetricSpace X] :
    ScaledMetric c (WithLp 2 (X × ℝ)) ≃ᵢ WithLp 2 (ScaledMetric c X × ℝ) :=
  (tangentScaledProductIsometry c X ℝ).trans
    (tangentWithLpProdIsometryEquiv (IsometryEquiv.refl _) (tangentScaledRealIsometry c))

/-- Rescaling a centered heat Gaussian scales its variance by c². -/
theorem tangentLineGaussian_map_scale (c τ : ℝ≥0) :
    (tangentLineGaussian τ : Measure ℝ).map (fun z => (c : ℝ) * z) =
      (tangentLineGaussian (c ^ 2 * τ) : Measure ℝ) := by
  change (gaussianReal 0 (2 * τ)).map (fun z => (c : ℝ) * z) =
    gaussianReal 0 (2 * (c ^ 2 * τ))
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow, NNReal.coe_ofNat]
    ring

/-- Exact product-law transport through the actual scaled split isometry. -/
theorem tangentScaledProductRealIsometry_map_probability
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (c : ℝ≥0) [NeZero c]
    (μ : ProbabilityMeasure X) (τ : ℝ≥0) :
    (tangentProductProbability μ (tangentLineGaussian τ) : Measure (WithLp 2 (X × ℝ))).map
      (fun p => tangentScaledProductRealIsometry c X (ScaledMetric.mk p)) =
      (tangentProductProbability (ProbabilityMeasure.map μ (ScaledMetric.mk (c := c)))
        (tangentLineGaussian (c ^ 2 * τ)) : Measure (WithLp 2 (ScaledMetric c X × ℝ))) := by
  rw [tangentProductProbability_toMeasure]
  have hm : Measurable (fun p : WithLp 2 (X × ℝ) =>
      tangentScaledProductRealIsometry c X (ScaledMetric.mk p)) :=
    (tangentScaledProductRealIsometry c X).continuous.measurable.comp ScaledMetric.measurable_mk
  have hz : Measurable (fun z : ℝ => (c : ℝ) * z) := by fun_prop
  rw [Measure.map_map hm (WithLp.measurable_toLp 2 _)]
  change ((μ : Measure X).prod (tangentLineGaussian τ : Measure ℝ)).map
    ((WithLp.toLp 2) ∘ Prod.map ScaledMetric.mk (fun z => (c : ℝ) * z)) = _
  rw [← Measure.map_map (WithLp.measurable_toLp 2 _) (ScaledMetric.measurable_mk.prodMap hz),
    ← Measure.map_prod_map (μ : Measure X) (tangentLineGaussian τ : Measure ℝ)
      ScaledMetric.measurable_mk hz, tangentLineGaussian_map_scale]
  rfl

/-- Transport an existing ambient split slice, rather than constructing a
metric flow on an arbitrary product. -/
def tangentRescaledSplitIsometry
    {X A : Type*} [MetricSpace X] [MetricSpace A]
    (c : ℝ≥0) [NeZero c] (e : WithLp 2 (X × ℝ) ≃ᵢ A) :
    ScaledMetric c A ≃ᵢ WithLp 2 (ScaledMetric c X × ℝ) :=
  (ScaledMetric.congr c e.symm).trans (tangentScaledProductRealIsometry c X)

-- Preserve the native rescaled-slice instances during the kernel rewrite.
set_option backward.isDefEq.respectTransparency true in
/-- An actual kernel row of an existing ambient flow with a split Gaussian
law retains that law under the native parabolic rescaling. Both the rescaled
metric and rescaled kernel here are the primary native definitions. -/
theorem parabolicRescale_split_kernel_row
    {I : Set ℝ} (P : Bamler.MetricFlow I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)
    {s t : Bamler.MetricFlow.parabolicTimes I c t₀} (hst : s ≤ t)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (e : WithLp 2 (X × ℝ) ≃ᵢ P.Slice (Bamler.MetricFlow.parabolicPreTime s))
    (x : P.Slice (Bamler.MetricFlow.parabolicPreTime t))
    (μ : ProbabilityMeasure X) (τ : ℝ≥0)
    (hrow : P.kernel _ _ (Bamler.MetricFlow.parabolicPreTime_le_iff.mpr hst) x =
      (tangentProductProbability μ (tangentLineGaussian τ) : Measure (WithLp 2 (X × ℝ))).map e) :
    ((P.parabolicRescale c t₀).kernel s t hst (P.parabolicRescaleEquiv c t₀ t x)).map
      (tangentRescaledSplitIsometry c e) =
      (tangentProductProbability (ProbabilityMeasure.map μ (ScaledMetric.mk (c := c)))
        (tangentLineGaussian (c ^ 2 * τ)) : Measure (WithLp 2 (ScaledMetric c X × ℝ))) := by
  rw [Bamler.MetricFlow.parabolicRescale_kernel_apply, hrow]
  change (((tangentProductProbability μ (tangentLineGaussian τ) :
    Measure (WithLp 2 (X × ℝ))).map e).map
    (ScaledMetric.mk (c := c))).map (tangentRescaledSplitIsometry c e) = _
  rw [Measure.map_map ScaledMetric.measurable_mk e.continuous.measurable,
    Measure.map_map (tangentRescaledSplitIsometry c e).continuous.measurable
      (ScaledMetric.measurable_mk.comp e.continuous.measurable)]
  have he : (tangentRescaledSplitIsometry c e) ∘ (ScaledMetric.mk ∘ e) =
      fun p => tangentScaledProductRealIsometry c X (ScaledMetric.mk p) := by
    funext p
    change tangentScaledProductRealIsometry c X (ScaledMetric.mk (e.symm (e p))) = _
    rw [IsometryEquiv.symm_apply_apply]
  rw [he]
  exact tangentScaledProductRealIsometry_map_probability c μ τ

/-- Native parabolic time scaling cancels the Gaussian variance scaling exactly. -/
theorem tangent_scaled_elapsed_time {I : Set ℝ} (c : ℝ≥0) [NeZero c] (t₀ : ℝ)
    {s t : Bamler.MetricFlow.parabolicTimes I c t₀} (hst : s ≤ t) :
    c ^ 2 * Real.toNNReal
      ((Bamler.MetricFlow.parabolicPreTime t : ℝ) - Bamler.MetricFlow.parabolicPreTime s) =
        Real.toNNReal ((t : ℝ) - s) := by
  have hpre : (Bamler.MetricFlow.parabolicPreTime s : ℝ) ≤
      Bamler.MetricFlow.parabolicPreTime t :=
    Bamler.MetricFlow.parabolicPreTime_le_iff.mpr hst
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (sub_nonneg.mpr hpre),
    Real.coe_toNNReal _ (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
  exact (Bamler.MetricFlow.sub_parabolicTimes s t).symm

/-- At a fixed rescaled time the retained Gaussian is independent of the
rescaling factor: its variance is twice the actual rescaled elapsed time. -/
theorem parabolicRescale_split_heat_kernel_row
    {I : Set ℝ} (P : Bamler.MetricFlow I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)
    {s t : Bamler.MetricFlow.parabolicTimes I c t₀} (hst : s ≤ t)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (e : WithLp 2 (X × ℝ) ≃ᵢ P.Slice (Bamler.MetricFlow.parabolicPreTime s))
    (x : P.Slice (Bamler.MetricFlow.parabolicPreTime t))
    (μ : ProbabilityMeasure X)
    (hrow : P.kernel _ _ (Bamler.MetricFlow.parabolicPreTime_le_iff.mpr hst) x =
      (tangentProductProbability μ (tangentLineGaussian (Real.toNNReal
        ((Bamler.MetricFlow.parabolicPreTime t : ℝ) - Bamler.MetricFlow.parabolicPreTime s))) :
          Measure (WithLp 2 (X × ℝ))).map e) :
    ((P.parabolicRescale c t₀).kernel s t hst (P.parabolicRescaleEquiv c t₀ t x)).map
      (tangentRescaledSplitIsometry c e) =
      (tangentProductProbability (ProbabilityMeasure.map μ (ScaledMetric.mk (c := c)))
        (tangentLineGaussian (Real.toNNReal ((t : ℝ) - s))) :
          Measure (WithLp 2 (ScaledMetric c X × ℝ))) := by
  simpa only [tangent_scaled_elapsed_time c t₀ hst] using
    parabolicRescale_split_kernel_row P c t₀ hst e x μ _ hrow

end RicciFlow.VolumeDichotomy
