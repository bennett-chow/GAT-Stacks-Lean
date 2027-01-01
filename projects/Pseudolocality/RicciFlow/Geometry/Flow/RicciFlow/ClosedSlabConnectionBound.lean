/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ConnectionReferenceDerivative
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Connection.Family.MetricDifference
import DifferentialGeometry.Geometry.Connection.VariationNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointChartCurvature
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Connection transport on a closed Ricci-flow slab -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- Metric comparison and the actual covariant Ricci derivative bound give a
uniform connection-difference bound on the entire closed slab. No time collar
or positive-time buffer is assumed. -/
theorem IsRicciFlowOn.connection_difference_bound_on_closed_slab
    {g : ℝ → SmoothRiemannianMetric I M} {a b c R : ℝ}
    (hg : IsRicciFlowOn g (Icc a b)) (hab : a < b) (hR : 0 ≤ R)
    (hNR : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (normSq0S (g t) x 3 (metricNablaRic (g t) x)) ≤ R)
    (hcompare : ∀ t ∈ Icc a b, ∀ (x : M) (v : TangentSpace I x),
      Real.sqrt ((g a).inner x v v) ≤ Real.exp c * Real.sqrt ((g t).inner x v v) ∧
      Real.sqrt ((g t).inner x v v) ≤ Real.exp c * Real.sqrt ((g a).inner x v v)) :
    ∀ t ∈ Icc a b, ∀ (x : M) (u w : TangentSpace I x),
      Real.sqrt ((g a).inner x
        (CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g a)) x u w)
        (CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g a)) x u w)) ≤
        (3 * R * Real.exp (3 * c) * (b - a)) *
          Real.sqrt ((g a).inner x u u) * Real.sqrt ((g a).inner x w w) := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hab)
  let V := 3 * R * Real.exp (3 * c)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hspeed (s : ℝ) (hs : s ∈ Icc a b) (x : M) (u w : TangentSpace I x) :
      Real.sqrt ((g a).inner x (connectionVariationSpeed S s x u w)
        (connectionVariationSpeed S s x u w)) ≤
        V * Real.sqrt ((g a).inner x u u) * Real.sqrt ((g a).inner x w w) := by
    apply norm_connection_variation_le_of_metric_comparison (g a) (g s) x
      (metricNablaRic (g s) x) (connectionVariationSpeed S s x u w) u w
    · intro v
      exact inner_metricSharp (g s) x (koszulRicciCovector (metricNablaRic (g s) x) u w) v
    · exact hNR s hs x
    · exact fun v => (hcompare s hs x v).1
    · exact fun v => (hcompare s hs x v).2
  have hpair (t : ℝ) (ht : t ∈ Icc a b) (x : M) (u w v : TangentSpace I x) :
      |(g a).inner x (CovariantDerivative.difference
        (LeviCivita (g t)) (LeviCivita (g a)) x u w) v| ≤
        (V * (b - a) * Real.sqrt ((g a).inner x u u) *
          Real.sqrt ((g a).inner x w w)) * Real.sqrt ((g a).inner x v v) := by
    let f := fun s => (g a).inner x (CovariantDerivative.difference
      (LeviCivita (g s)) (LeviCivita (g a)) x u w) v
    let f' := fun s => (g a).inner x (connectionVariationSpeed S s x u w) v
    have hzero : f a = 0 := by
      have hh := congrFun (DifferentialGeometry.PDE.DeTurck.connectionDifference_self (g a)) x
      have hz := congrArg (fun A : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x => A u w) hh
      change CovariantDerivative.difference (LeviCivita (g a)) (LeviCivita (g a)) x u w = 0 at hz
      dsimp only [f]
      rw [hz, map_zero, zero_apply]
    have hcont : ContinuousOn f (Icc a b) := by
      let : NormedAddCommGroup (TangentSpace I x) := by
        change NormedAddCommGroup E
        infer_instance
      let : NormedSpace ℝ (TangentSpace I x) := by
        change NormedSpace ℝ E
        infer_instance
      have hc : Continuous (fun z : TangentSpace I x => (g a).inner x z v) :=
        (((g a).inner x).flip v).continuous
      exact hc.comp_continuousOn
        (continuousOn_connection_difference_of_locally_smooth_metric
          hg.metric_local_extension (uniqueDiffOn_Icc hab) (g a) x u w)
    have hbnd (s : ℝ) (hs : s ∈ Icc a b) :
        |f' s| ≤ V * Real.sqrt ((g a).inner x u u) *
          Real.sqrt ((g a).inner x w w) * Real.sqrt ((g a).inner x v v) :=
      (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (g a) x _ v).trans
        (mul_le_mul_of_nonneg_right (hspeed s hs x u w) (Real.sqrt_nonneg _))
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      change |f a| ≤ _
      rw [hzero, abs_zero]
      positivity
    · obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hcont.mono (Icc_subset_Icc le_rfl ht.2)) (fun s hs =>
          hasDerivAt_connection_difference_pairing_reference S hS a
            (show s ∈ Ioo a b from ⟨hs.1, hs.2.trans_le ht.2⟩) x u w v)
      have hbnd' := hbnd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [heq, hzero, sub_zero, abs_div, abs_of_pos (sub_pos.mpr hlt)] at hbnd'
      have hh := (div_le_iff₀ (sub_pos.mpr hlt)).mp hbnd'
      change |f t| ≤ _
      calc
        _ ≤ (V * Real.sqrt ((g a).inner x u u) * Real.sqrt ((g a).inner x w w) *
            Real.sqrt ((g a).inner x v v)) * (t - a) := hh
        _ ≤ (V * Real.sqrt ((g a).inner x u u) * Real.sqrt ((g a).inner x w w) *
            Real.sqrt ((g a).inner x v v)) * (b - a) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity)
        _ = _ := by ring
  intro t ht x u w
  let z := CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g a)) x u w
  let A := V * (b - a) * Real.sqrt ((g a).inner x u u) * Real.sqrt ((g a).inner x w w)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hh := hpair t ht x u w z
  change |(g a).inner x z z| ≤ A * Real.sqrt ((g a).inner x z z) at hh
  have hq := metric_inner_self_nonneg (g a) x z
  rw [abs_of_nonneg hq] at hh
  have hs := Real.sqrt_nonneg ((g a).inner x z z)
  have hs2 := Real.sq_sqrt hq
  change Real.sqrt ((g a).inner x z z) ≤ A
  nlinarith [sq_nonneg (Real.sqrt ((g a).inner x z z) - A)]

end RicciFlow.Geometry.Flow
