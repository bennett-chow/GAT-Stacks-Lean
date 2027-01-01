/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.PhysicalPairing
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompactMetricProducer
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompactDensityProducer
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! Physical coefficient estimates derived from metric comparison and actual density. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [T2Space M] [SigmaCompactSpace M] in
/-- The inverse musical map has the physical bound forced by the lower metric comparison. -/
theorem inverse_musical_quadratic_bound (h g : SmoothRiemannianMetric I M) (x : M)
    (C : ℝ) (hC : 0 ≤ C)
    (hcomp : ∀ w : TangentSpace I x, h.inner x w w ≤ C * g.inner x w w)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    h.inner x (metricSharp g x α.toLinearMap) (metricSharp g x α.toLinearMap) ≤
      C ^ 2 * covPair h x α α := by
  let v := metricSharp h x α.toLinearMap
  let w := metricSharp g x α.toLinearMap
  have hw := metric_inner_self_nonneg h x w
  have he : g.inner x w w = h.inner x v w := by
    exact (inner_metricSharp g x α.toLinearMap w).trans
      (inner_metricSharp h x α.toLinearMap w).symm
  have hs := hcomp w
  rw [he] at hs
  have hcross : 0 ≤ h.inner x v w := by
    rw [← he]
    exact metric_inner_self_nonneg g x w
  have hsq := (sq_le_sq₀ hw (mul_nonneg hC hcross)).mpr hs
  have hcs := mul_le_mul_of_nonneg_left
    (SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq h x v w) (sq_nonneg C)
  rw [mul_pow] at hsq
  change h.inner x w w ≤ C ^ 2 * covPair h x α α
  rw [covPair_eq_sharp]
  by_cases hz : w = 0
  · rw [hz]
    simpa only [map_zero, zero_apply] using
      mul_nonneg (sq_nonneg C) (metric_inner_self_nonneg h x v)
  · have hp := h.pos x w hz
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [hsq.trans hcs]

/-- Density times the inverse musical map satisfies a derived physical covector bound. -/
theorem covCoefficient_norm_bound (h g : SmoothRiemannianMetric I M) (x : M)
    (C D : ℝ) (hC : 0 ≤ C) (hD : density h g x ≤ D)
    (hcomp : ∀ w : TangentSpace I x, h.inner x w w ≤ C * g.inner x w w)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    covNorm h x (covCoefficient h g x α) ≤ (D * C) * covNorm h x α := by
  have hd := (density_positive h g x).le
  have hn := covPair_nonneg h x α
  have hquad := inverse_musical_quadratic_bound h g x C hC hcomp α
  have hsqrt : Real.sqrt (h.inner x (metricSharp g x α.toLinearMap)
      (metricSharp g x α.toLinearMap)) ≤ C * Real.sqrt (covPair h x α α) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (metric_inner_self_nonneg h x _), mul_pow, Real.sq_sqrt hn]
    exact hquad
  unfold covNorm
  rw [covPair_eq_sharp, sharp_covCoefficient, SmoothRiemannianMetric.metric_inner_smul_self h,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  calc
    _ ≤ density h g x * (C * Real.sqrt (covPair h x α α)) :=
      mul_le_mul_of_nonneg_left hsqrt hd
    _ ≤ D * (C * Real.sqrt (covPair h x α α)) :=
      mul_le_mul_of_nonneg_right hD (mul_nonneg hC (Real.sqrt_nonneg _))
    _ = _ := by ring
omit [T2Space M] [SigmaCompactSpace M] in
/-- The forward musical map is bounded in the fixed reference metric by upper comparison. -/
theorem forward_musical_quadratic_bound (h g : SmoothRiemannianMetric I M) (x : M)
    (C : ℝ) (hC : 0 ≤ C)
    (hcomp : ∀ w : TangentSpace I x, g.inner x w w ≤ C * h.inner x w w)
    (v : TangentSpace I x) :
    h.inner x (metricSharp h x (g.inner x v).toLinearMap)
      (metricSharp h x (g.inner x v).toLinearMap) ≤ C ^ 2 * h.inner x v v := by
  let w := metricSharp h x (g.inner x v).toLinearMap
  have he : h.inner x w w = g.inner x v w := inner_metricSharp h x _ w
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x v w
  rw [← he] at hcs
  have hmul := mul_le_mul (hcomp v) (hcomp w)
    (metric_inner_self_nonneg g x w) (mul_nonneg hC (metric_inner_self_nonneg h x v))
  by_cases hz : w = 0
  · change h.inner x w w ≤ _
    rw [hz]
    simpa only [map_zero, zero_apply] using
      mul_nonneg (sq_nonneg C) (metric_inner_self_nonneg h x v)
  · have hp := h.pos x w hz
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [hcs.trans hmul]

/-- The inverse coefficient uses the same reference norm and the swapped physical density. -/
theorem covCoefficient_inverse_norm_bound (h g : SmoothRiemannianMetric I M) (x : M)
    (C D : ℝ) (hC : 0 ≤ C) (hD : density g h x ≤ D)
    (hcomp : ∀ w : TangentSpace I x, g.inner x w w ≤ C * h.inner x w w)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    covNorm h x (covCoefficient g h x α) ≤ (D * C) * covNorm h x α := by
  let v := metricSharp h x α.toLinearMap
  let w := metricSharp h x (g.inner x v).toLinearMap
  have hd := (density_positive g h x).le
  have hn := covPair_nonneg h x α
  have hquad := forward_musical_quadratic_bound h g x C hC hcomp v
  have he : metricSharp h x (covCoefficient g h x α).toLinearMap =
      density g h x • w := by
    change (metricFlatMap h x).symm (density g h x • (g.inner x v).toLinearMap) = _
    exact map_smul _ _ _
  have hsqrt : Real.sqrt (h.inner x w w) ≤ C * Real.sqrt (covPair h x α α) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (metric_inner_self_nonneg h x _), mul_pow, Real.sq_sqrt hn,
      covPair_eq_sharp]
    exact hquad
  unfold covNorm
  rw [covPair_eq_sharp, he, SmoothRiemannianMetric.metric_inner_smul_self h,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  calc
    _ ≤ density g h x * (C * Real.sqrt (covPair h x α α)) :=
      mul_le_mul_of_nonneg_left hsqrt hd
    _ ≤ D * (C * Real.sqrt (covPair h x α α)) :=
      mul_le_mul_of_nonneg_right hD (mul_nonneg hC (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- Both physical zero-order coefficient bounds follow from smooth metrics on a compact set. -/
theorem fixed_compact_covCoefficient_bounds (h g : SmoothRiemannianMetric I M)
    (K : Set M) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ CovBound h (covCoefficient h g) K C ∧
      CovBound h (covCoefficient g h) K C := by
  have hcont : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 {0}
      (fun _ x => metricTensorField g x) :=
    (metricTensorField g).contMDiff.continuous.comp continuous_snd
  obtain ⟨A, hA, hmetric⟩ := compact_metric_equivalence_source (fun _ => g) h
    (isCompact_singleton : IsCompact ({0} : Set ℝ)) hK hcont
  have hAp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (riemannianVolumeDensity_contMDiff h g).continuous.continuousOn
  obtain ⟨Q, hQ⟩ := hK.exists_bound_of_continuousOn
    (riemannianVolumeDensity_contMDiff g h).continuous.continuousOn
  let D := max 1 (max R Q)
  have hD : 1 ≤ D := le_max_left _ _
  have hDnn : 0 ≤ D := zero_le_one.trans hD
  have hρ : ∀ x ∈ K, density h g x ≤ D ∧ density g h x ≤ D := by
    intro x hx
    constructor
    · have hr : |density h g x| ≤ R := by
        simpa only [Real.norm_eq_abs] using hR x hx
      exact (le_abs_self _).trans (hr.trans
        ((le_max_left R Q).trans (le_max_right 1 _)))
    · have hq : |density g h x| ≤ Q := by
        simpa only [Real.norm_eq_abs] using hQ x hx
      exact (le_abs_self _).trans (hq.trans
        ((le_max_right R Q).trans (le_max_right 1 _)))
  have hDA : 1 ≤ D * A := calc
    1 ≤ D := hD
    _ = D * 1 := by ring
    _ ≤ D * A := mul_le_mul_of_nonneg_left hA hDnn
  refine ⟨D * A, hDA, ?_, ?_⟩
  · intro x hx α
    apply covCoefficient_norm_bound h g x A D hAp.le (hρ x hx).1
    intro w
    have hlow := (hmetric 0 (mem_singleton 0) x hx w).1
    have hm := mul_le_mul_of_nonneg_left hlow hAp.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hAp.ne', one_mul] using hm
  · intro x hx α
    exact covCoefficient_inverse_norm_bound h g x A D hAp.le (hρ x hx).2
      (fun w => (hmetric 0 (mem_singleton 0) x hx w).2) α
end Pro.MovingMass
