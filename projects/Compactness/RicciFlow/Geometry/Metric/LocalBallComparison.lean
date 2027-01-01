/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.ExplicitPathLength
import RicciFlow.Topology.FirstExit

/-!
# Sharp local first-exit and centered ball comparison

Only a local quadratic-form comparison is used. No completeness or minimizing
geodesic is assumed; near minimizers come from the actual distance definition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology BigOperators
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At a first exit, the prefix has length at least the sharp rescaled radius.
Only the quadratic bound inside the original ball is used. -/
theorem riemannianPathELength_first_exit_bound
    (g h : SmoothRiemannianMetric I M) (p : M) {R Q t : ℝ} (hQ : 0 < Q)
    (gamma : ℝ → M) (hgamma : PiecewiseContMDiffOn I 1 gamma 0 t) (ht : 0 ≤ t)
    (hstart : gamma 0 = p)
    (hstay : ∀ s ∈ Ioo 0 t, riemannianEDistOf g p (gamma s) < ENNReal.ofReal R)
    (hexit : ¬ riemannianEDistOf g p (gamma t) < ENNReal.ofReal R)
    (hlocal : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal R →
      ∀ v : TangentSpace I q, g.inner q v v ≤ Q * h.inner q v v) :
    ENNReal.ofReal (R / Real.sqrt Q) ≤ riemannianPathELength h gamma 0 t := by
  have hdist : riemannianEDistOf g p (gamma t) ≤ riemannianPathELength g gamma 0 t := by
    simpa only [hstart] using riemannianEDistOf_le_riemannianPathELength g gamma hgamma ht
  have hcompare := riemannianPathELength_le_of_quad g h hQ gamma 0 t
    (fun s hs => hlocal (gamma s) (hstay s hs))
  rw [ENNReal.ofReal_div_of_pos (Real.sqrt_pos.mpr hQ),
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
      ENNReal.ofReal_ne_top, mul_comm]
  exact (le_of_not_gt hexit).trans (hdist.trans hcompare)

/-- Every piecewise C1 path leaving a ball has a first exit with the sharp length bound. -/
theorem exists_first_exit_riemannianPathELength [RegularSpace M]
    (g h : SmoothRiemannianMetric I M) (p : M) {R Q : ℝ} (hR : 0 < R) (hQ : 0 < Q)
    (gamma : ℝ → M) (hgamma : PiecewiseContMDiffOn I 1 gamma 0 1)
    (hstart : gamma 0 = p)
    (hend : ¬ riemannianEDistOf g p (gamma 1) < ENNReal.ofReal R)
    (hlocal : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal R →
      ∀ v : TangentSpace I q, g.inner q v v ≤ Q * h.inner q v v) :
    ∃ t ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Ico (0 : ℝ) t, riemannianEDistOf g p (gamma s) < ENNReal.ofReal R) ∧
      (¬ riemannianEDistOf g p (gamma t) < ENNReal.ofReal R) ∧
      gamma t ∈ frontier {q | riemannianEDistOf g p q < ENNReal.ofReal R} ∧
      ENNReal.ofReal (R / Real.sqrt Q) ≤ riemannianPathELength h gamma 0 t := by
  let U := {q : M | riemannianEDistOf g p q < ENNReal.ofReal R}
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDistOf g p) continuous_const
  have hstartU : gamma 0 ∈ U := by
    change riemannianEDistOf g p (gamma 0) < ENNReal.ofReal R
    rw [hstart,riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  obtain ⟨t,ht,hstay,hexit⟩ := hU.exists_first_exit_Icc hgamma.continuousOn hstartU hend
  refine ⟨t,ht,hstay,hexit,?_,?_⟩
  · exact hU.mem_frontier_of_first_exit_Icc ht.1
      (hgamma.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)) hstay hexit
  exact riemannianPathELength_first_exit_bound g h p hQ gamma
    (hgamma.mono_Icc le_rfl ht.1.le ht.2) ht.1.le hstart
    (fun s hs => hstay s ⟨hs.1.le,hs.2⟩) hexit hlocal

/-- Sharp centered ball containment from a local quadratic-form bound.
No completeness or control outside the original ball is required. -/
theorem riemannianEDistOf_ball_subset_of_local_quad_centered
    [RegularSpace M]
    (g h : SmoothRiemannianMetric I M) (p : M) {R Q : ℝ} (hQ : 0 < Q)
    (hlocal : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal R →
      ∀ v : TangentSpace I q, g.inner q v v ≤ Q * h.inner q v v) :
    {q | riemannianEDistOf h p q < ENNReal.ofReal (R / Real.sqrt Q)} ⊆
      {q | riemannianEDistOf g p q < ENNReal.ofReal R} := by
  intro q hq
  by_cases hR : 0 < R
  · obtain ⟨gamma,h0,h1,hgamma,hlen⟩ := exists_riemannianPathELength_lt h p q _ hq
    by_contra hnot
    have hend : ¬ riemannianEDistOf g p (gamma 1) < ENNReal.ofReal R := by simpa [h1] using hnot
    obtain ⟨t,ht,_,_,_,hbound⟩ := exists_first_exit_riemannianPathELength g h p hR hQ gamma
      (.of_contMDiffOn hgamma.contMDiffOn) h0 hend hlocal
    exact (not_lt_of_ge (hbound.trans (riemannianPathELength_mono h gamma le_rfl ht.2))) hlen
  · have hz : ENNReal.ofReal (R / Real.sqrt Q) = 0 :=
      ENNReal.ofReal_eq_zero.mpr
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hR) (Real.sqrt_nonneg Q))
    simp only [mem_ofPred_eq,hz,not_lt_zero] at hq

end DifferentialGeometry
