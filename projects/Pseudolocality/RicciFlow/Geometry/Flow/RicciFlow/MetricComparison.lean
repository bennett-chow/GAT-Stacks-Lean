/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.DistanceLocalization
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison

/-!
# Actual Ricci-flow metric comparison and compact moving tubes

A global quadratic Ricci bound supplies joint distance continuity and chartwise
local Lipschitz regularity on a closed time slab. A bound B on the actual full
Riemann tensor norm gives the coefficient `(n - 1) * B` in the metric and distance
comparisons. Completeness of one reference slice then gives compactness of the
closed space-time tubes of bounded radius.

The Ricci-flow equation is required in the interior. The actual solution's
endpoint metric continuity supplies the within-interval derivative used by the
pinned comparison theorem. No equation beyond the time slab is assumed.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Geometry.Flow
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [PreconnectedSpace M]

/-- A global Ricci bound for an actual flow supplies joint distance continuity on the
closed slab and local Lipschitz regularity in every space-time chart. The equation is
needed only in the interior; the actual flow supplies endpoint metric continuity. -/
theorem spacetime_distance_regular_of_abs_ricci_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hric : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (S.base.metric t) x v v| ≤ K * (S.base.metric t).inner x v v)
    (p : M) :
    ContinuousOn (fun z : ℝ × M => (riemannianEDistOf (S.base.metric z.1) p z.2).toReal)
      (Icc a b ×ˢ univ) ∧
    ∀ α : M, LocallyLipschitzOn (Icc a b ×ˢ (extChartAt I α).target)
      (fun z : ℝ × E =>
        (riemannianEDistOf (S.base.metric z.1) p ((extChartAt I α).symm z.2)).toReal) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hpde := metricPDE_Icc S hS hslab hreg
  have hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x y : M,
      riemannianEDistOf (S.base.metric s) x y ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (S.base.metric t) x y :=
    fun _ hs _ ht x y =>
      (riemannianEDistOf_exp_bounds_of_abs_ricciTensor_le S.base.metric
        (fun t ht x v => hpde t ht x v v) hric hs ht x y).2
  exact ⟨RicciFlow.Geometry.Metric.continuousOn_spacetime_distance_of_exp_comparison
    S.base.metric hab hK hcmp p,
    RicciFlow.Geometry.Metric.locallyLipschitzOn_chart_distance_of_exp_comparison
      S.base.metric hab hK hcmp p⟩

/-- The full Riemann norm bound supplies the trace coefficient `n - 1` in metric
and distance comparison. One complete reference slice then makes every bounded closed
moving-ball tube compact. All geometric objects belong to the actual given flow. -/
theorem metric_comparison_and_compact_tubes_of_rmNorm_le
    [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b B τ : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (S.base.metric t) x 4
        (metricRm04At (S.base.metric t) x)) ≤ B)
    (hτ : τ ∈ Icc a b) (hg : RiemannianMetricComplete (S.base.metric τ)) :
    let K := ((Module.finrank ℝ E : ℝ) - 1) * B
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      Real.exp (-(2 * K * |s - t|)) * (S.base.metric t).inner x v v ≤
          (S.base.metric s).inner x v v ∧
        (S.base.metric s).inner x v v ≤
          Real.exp (2 * K * |s - t|) * (S.base.metric t).inner x v v) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x y : M,
      ENNReal.ofReal (Real.exp (-K * |s - t|)) * riemannianEDistOf (S.base.metric t) x y ≤
          riemannianEDistOf (S.base.metric s) x y ∧
        riemannianEDistOf (S.base.metric s) x y ≤
          ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (S.base.metric t) x y) ∧
    ∀ (p : M) (R : ℝ), IsCompact
      {z : ℝ × M | z.1 ∈ Icc a b ∧ (riemannianEDistOf (S.base.metric z.1) p z.2).toReal ≤ R} := by
  let K := ((Module.finrank ℝ E : ℝ) - 1) * B
  have hn : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have h := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hK : 0 ≤ K := mul_nonneg hn hB
  have hric : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (S.base.metric t) x v v| ≤ K * (S.base.metric t).inner x v v := by
    intro t ht x v
    have hv : 0 ≤ (S.base.metric t).inner x v v := by
      by_cases hv : v = 0
      · rw [hv]
        simp
      · exact ((S.base.metric t).pos x v hv).le
    exact (RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm
      (S.base.metric t) x v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRm t ht x) hn) hv)
  have hpde := metricPDE_Icc S hS hslab hreg
  have hd : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun u => (S.base.metric u).inner x v v) d (Icc a b) t ∧
        |d| ≤ (2 * K) * (S.base.metric t).inner x v v := by
    intro t ht x v
    refine ⟨_, hpde t ht x v v, ?_⟩
    rw [abs_mul, abs_neg, abs_two]
    nlinarith only [hric t ht x v]
  have he : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x y : M,
      ENNReal.ofReal (Real.exp (-K * |s - t|)) * riemannianEDistOf (S.base.metric t) x y ≤
          riemannianEDistOf (S.base.metric s) x y ∧
        riemannianEDistOf (S.base.metric s) x y ≤
          ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (S.base.metric t) x y :=
    fun _ hs _ ht x y => riemannianEDistOf_exp_bounds_of_abs_ricciTensor_le S.base.metric
      (fun t ht x v => hpde t ht x v v) hric hs ht x y
  refine ⟨?_, he, ?_⟩
  · intro s hs t ht x v
    have hst := inner_le_exp_mul_inner_of_abs_deriv_le S.base.metric x v
      (fun r hr => hd r hr x v) hs ht
    have hts := inner_le_exp_mul_inner_of_abs_deriv_le S.base.metric x v
      (fun r hr => hd r hr x v) ht hs
    rw [abs_sub_comm t s] at hts
    refine ⟨?_, hst⟩
    calc
      Real.exp (-(2 * K * |s - t|)) * (S.base.metric t).inner x v v ≤
          Real.exp (-(2 * K * |s - t|)) *
            (Real.exp (2 * K * |s - t|) * (S.base.metric s).inner x v v) :=
        mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
      _ = (S.base.metric s).inner x v v := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro p R
    exact RicciFlow.Geometry.Metric.isCompact_moving_closed_ball_of_exp_comparison
      S.base.metric hab hK hτ (fun s hs t ht x y => (he s hs t ht x y).2) hg p

end RicciFlow.Geometry.Flow
