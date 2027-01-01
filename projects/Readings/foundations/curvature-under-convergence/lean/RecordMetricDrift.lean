/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Family.Continuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Metric drift from the round shrinking factor

For a fixed pair of tangent vectors, the time derivative of the metric divided
by its round shrinking factor detects the covariant Einstein defect. Cauchy's
mean value theorem identifies its entire drift with one intermediate value.
-/

set_option autoImplicit false

namespace RicciFlow.RecordMetricDrift

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The affine factor of a round three-dimensional flow whose terminal scalar curvature is one. -/
noncomputable def roundFactor (t : ℝ) : ℝ := 1 - 2 / 3 * t

private theorem factor_pos {t : ℝ} (ht : t ≤ 0) : 0 < roundFactor t := by
  dsimp [roundFactor]
  linarith

private theorem factor_hasDerivAt (t : ℝ) : HasDerivAt roundFactor (-(2 / 3)) t := by
  change HasDerivAt (fun x : ℝ => (1 : ℝ) - (2 / 3 : ℝ) * x) (-(2 / 3 : ℝ)) t
  convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 / 3 : ℝ)) using 1
  · funext y
    rfl
  · ring


/-- For a genuine Ricci flow, dividing a metric component by the affine round
factor changes its velocity into the corresponding covariant Einstein defect. -/
theorem compensated_metric_hasDerivAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (ht0 : t ≤ 0)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun q => (S.base.metric q).inner x v w / roundFactor q)
      (-2 / roundFactor t * (S.ricciAt t x (vec2 v w) -
        (S.base.metric t).inner x v w / (3 * roundFactor t))) t := by
  have hflow : HasDerivAt (fun q => (S.base.metric q).inner x v w)
      (-2 * S.ricciAt t x (vec2 v w)) t :=
    (hS.equation ⟨t, ht⟩ x v w).hasDerivAt (D.regular_mem_nhds ht)
  convert hflow.div (factor_hasDerivAt t) (factor_pos ht0).ne' using 1
  field_simp [(factor_pos ht0).ne']
  ring
-- End of compensated_metric_hasDerivAt

/-- The compensated metric component at the earlier time differs from its
terminal value by the Einstein defect at one intermediate time times an exact
logarithmic factor. Only interior times need be regular. -/
theorem exists_metric_drift_eq {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s : ℝ} (hs : s < 0) (hslab : Icc s 0 ⊆ D.carrier)
    (hreg : Ioo s 0 ⊆ D.regular) (x : M) (v w : TangentSpace I x) :
    ∃ u ∈ Ioo s 0, (S.base.metric s).inner x v w / roundFactor s -
      (S.base.metric 0).inner x v w = 3 * Real.log (roundFactor s) *
        (S.ricciAt u x (vec2 v w) - (S.base.metric u).inner x v w / (3 * roundFactor u)) := by
  let c := roundFactor
  let f := fun t : ℝ => (S.base.metric t).inner x v w / c t
  let e := fun t : ℝ => S.ricciAt t x (vec2 v w) - (S.base.metric t).inner x v w / (3 * c t)
  have hc (t : ℝ) (ht : t ∈ Icc s 0) : 0 < c t := factor_pos ht.2
  have hmetric : ContinuousOn (fun t => (S.base.metric t).inner x v w) (Icc s 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hev := tensor0SFamilyContinuousOnSet.eval_continuous
      (hA := metricTensor_cont_of_metricFamilySmoothOn S.family.metric hS.smoothMetric)
      (P := {t : ℝ // t ∈ Icc s 0}) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun t => hslab t.2) continuous_const
      (v := fun i _ => vec2 v w i) (fun i => continuous_const)
    refine hev.congr ?_
    intro t
    rw [Tensor0SBundle.metricTensorField_apply]
    rfl
  have hcCont : Continuous c := continuous_iff_continuousAt.mpr fun t =>
    (factor_hasDerivAt t).continuousAt
  have hf : ContinuousOn f (Icc s 0) :=
    hmetric.div hcCont.continuousOn (fun t ht => (hc t ht).ne')
  have hl : ContinuousOn (fun t => Real.log (c t)) (Icc s 0) :=
    hcCont.continuousOn.log (fun t ht => (hc t ht).ne')
  obtain ⟨u, hu, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun t => -2 / c t * e t) hs hf
    (fun t ht => compensated_metric_hasDerivAt S hS (hreg ht) ht.2.le x v w)
    (fun t => Real.log (c t)) (fun t => -(2 / 3) / c t) hl
    (fun t ht => (factor_hasDerivAt t).log (factor_pos ht.2.le).ne')
  refine ⟨u, hu, ?_⟩
  have hz : c 0 = 1 := by norm_num [c, roundFactor]
  simp only [hz, Real.log_one, zero_sub, f, div_one] at h
  change (S.base.metric s).inner x v w / c s - (S.base.metric 0).inner x v w =
    3 * Real.log (c s) * e u
  have hu0 := (hc u (Ioo_subset_Icc_self hu)).ne'
  have hs0 := (hc s (left_mem_Icc.mpr hs.le)).ne'
  field_simp [hu0, hs0] at h ⊢
  linarith only [h]
-- End of exists_metric_drift_eq

/-- A uniform component bound for the Einstein defect integrates to an explicit
logarithmic bound on the original, fixed tangent-vector evaluation. -/
theorem abs_compensated_metric_drift_le {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s B : ℝ} (hs : s ≤ 0) (hslab : Icc s 0 ⊆ D.carrier)
    (hreg : Ioo s 0 ⊆ D.regular) (x : M) (v w : TangentSpace I x)
    (hB : ∀ t ∈ Ioo s 0, |S.ricciAt t x (vec2 v w) -
      (S.base.metric t).inner x v w / (3 * roundFactor t)| ≤ B) :
    |(S.base.metric s).inner x v w / roundFactor s - (S.base.metric 0).inner x v w| ≤
      3 * Real.log (roundFactor s) * B := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [roundFactor]
  obtain ⟨u, hu, h⟩ := exists_metric_drift_eq S hS hs hslab hreg x v w
  have hfactor : 1 ≤ roundFactor s := by dsimp [roundFactor]; linarith
  have hlog : 0 ≤ 3 * Real.log (roundFactor s) := mul_nonneg (by norm_num) (Real.log_nonneg hfactor)
  rw [h, abs_mul, abs_of_nonneg hlog]
  exact mul_le_mul_of_nonneg_left (hB u hu) hlog
-- End of abs_compensated_metric_drift_le

end RicciFlow.RecordMetricDrift
