/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Curvature.Bounds.RicciTensorNorm
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Flat Ricci flows are stationary on closed time intervals

Vanishing actual Ricci curvature makes the metric pairings constant on the
open time interval. Actual coefficient continuity then supplies both closed
endpoints. Flatness supplies vanishing Ricci curvature without a soliton,
entropy, completeness, connectedness or positive-dimension hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- An actual Ricci solution with zero Ricci tensor on the open interval has
one and the same metric on the entire closed interval. Singleton and empty
intervals are included; no endpoint derivative is assumed by this theorem. -/
theorem metric_eq_of_ricciTensor_eq_zero_on_closed_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hRic : ∀ q ∈ Ioo a b, ∀ x : M, ∀ v w : TangentSpace I x,
      ricciTensor (S.base.metric q) x v w = 0) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, S.base.metric s = S.base.metric t := by
  intro s hs t ht
  by_cases hab : a < b
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hd (q : ℝ) (hq : q ∈ Ioo a b) :
        HasDerivAt (fun r => (S.base.metric r).inner x v w) 0 q := by
      have h := metricDerivAt S hS ⟨q, hregular hq⟩ x v w
      change HasDerivAt (fun r => (S.base.metric r).inner x v w)
        (-2 * metricRicciAt (S.base.metric q) x (vec2 v w)) q at h
      rw [metricRicciAt_apply_eq_ricciTensor, hRic q hq x v w, mul_zero] at h
      exact h
    have hc : ContinuousOn (fun r => (S.base.metric r).inner x v w) (Icc a b) :=
      (hS.smoothMetric.coeff_cont x v w).mono hcarrier
    obtain ⟨c, hca, hcb⟩ := exists_between hab
    have heq : EqOn (fun r => (S.base.metric r).inner x v w)
        (fun _ => (S.base.metric c).inner x v w) (Ioo a b) := by
      intro q hq
      exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
        (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hd r hr).deriv) hq ⟨hca, hcb⟩
    have hclosed : EqOn (fun r => (S.base.metric r).inner x v w)
        (fun _ => (S.base.metric c).inner x v w) (Icc a b) :=
      heq.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo hab.ne])
    exact (hclosed hs).trans (hclosed ht).symm
  · have hst : s = t := by linarith [hs.1, hs.2, ht.1, ht.2]
    rw [hst]

private theorem ricciTensor_eq_zero_of_normSqRm_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (hflat : normSq0S g x 4 (metricRm04At g x) = 0)
    (v w : TangentSpace I x) : ricciTensor g x v w = 0 := by
  have hcurv : curvDerivNorm 0 g x = 0 := by
    change Real.sqrt (normSq0S g x 4 (metricRm04At g x)) = 0
    rw [hflat, Real.sqrt_zero]
  have hle : Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ 0 := by
    simpa only [hcurv, mul_zero] using sqrt_normSq_metricRicci_le_curvDerivNorm g x
  have hroot : Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) = 0 :=
    le_antisymm hle (Real.sqrt_nonneg _)
  have hnorm : normSq0S g x 2 (metricRicciAt g x) = 0 := by
    have h := Real.sq_sqrt (normSq0S_nonneg g x 2 (metricRicciAt g x))
    rw [hroot, zero_pow (by decide : 2 ≠ 0)] at h
    exact h.symm
  have hRic := (normSq0S_eq_zero_iff g x 2 (metricRicciAt g x)).mp hnorm
  rw [← metricRicciAt_apply_eq_ricciTensor, hRic]
  rfl

/-- Flatness of the actual metric at every time of a closed Ricci-solution
interval makes all of those metrics equal, including both endpoints. -/
theorem metric_eq_of_curvature_zero_on_closed_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hflat : ∀ q ∈ Icc a b, ∀ x : M,
      normSq0S (S.base.metric q) x 4 (metricRm04At (S.base.metric q) x) = 0) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, S.base.metric s = S.base.metric t := by
  apply metric_eq_of_ricciTensor_eq_zero_on_closed_interval S hS hcarrier hregular
  intro q hq x v w
  exact ricciTensor_eq_zero_of_normSqRm_zero _ x
    (hflat q (Ioo_subset_Icc_self hq) x) v w

/-- The local-extension Ricci-flow interface supplies the same closed-interval
stationarity from actual flatness. A singleton interval needs no derivative
uniqueness, and a reversed interval has no admitted sampling times. -/
theorem IsRicciFlowOn.metric_eq_of_curvature_zero
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b))
    (hflat : ∀ q ∈ Icc a b, ∀ x : M,
      normSq0S (g q) x 4 (metricRm04At (g q) x) = 0) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, g s = g t := by
  intro s hs t ht
  by_cases hab : a < b
  · let D := RealTimeInterval.closed a b hab.le
    let S : SolutionOn (I := I) (M := M) D := { base.metric := g }
    have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
    exact metric_eq_of_curvature_zero_on_closed_interval S hS
      (fun _ h => h) (fun _ h => h) hflat s hs t ht
  · have hst : s = t := by linarith [hs.1, hs.2, ht.1, ht.2]
    rw [hst]

end RicciFlow.Geometry.Flow
