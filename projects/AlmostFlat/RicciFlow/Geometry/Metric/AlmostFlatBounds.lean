/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.AlmostFlat

/-! # Positive explicit bounds for the same almost-flat metric

A strict curvature-diameter bound allows both bounds to be enlarged slightly
to positive numbers without changing the threshold. This includes zero
curvature and zero diameter, and introduces no dimension restriction.
-/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.SmoothRiemannianMetric.AlmostFlatBound
open Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual strict almost-flat bound supplies positive curvature and
diameter bounds at the very same threshold, including the flat case. -/
theorem exists_pos_bounds {g : SmoothRiemannianMetric I M} {ε : ℝ}
    (h : g.AlmostFlatBound ε) :
    ∃ K > 0, ∃ D > 0,
      (∀ x v w, LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K) ∧
      (∀ x y, riemannianEDistOf g x y ≤ ENNReal.ofReal D) ∧ K * D ^ 2 < ε := by
  obtain ⟨hfinite, K, hK, hsec, hsmall⟩ := h
  let d := riemannianDiamOf g univ
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hc : ContinuousAt (fun t : ℝ => (K + t) * (d + t) ^ 2) 0 := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, (K + t) * (d + t) ^ 2 < ε :=
    hc.eventually (isOpen_Iio.mem_nhds (by simpa only [add_zero, mem_Iio, d] using hsmall))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  have hδ : 0 < r / 2 := by positivity
  refine ⟨K + r / 2, by linarith, d + r / 2, by linarith, ?_, ?_, ?_⟩
  · intro x v w hvw
    exact (hsec x v w hvw).trans (by linarith)
  · intro x y
    have hxy := (riemannianEDiamOf_le_iff g univ _).mp le_rfl x (mem_univ x) y (mem_univ y)
    have heq : ENNReal.ofReal d = riemannianEDiamOf g univ := ENNReal.ofReal_toReal hfinite
    exact hxy.trans (heq ▸ ENNReal.ofReal_le_ofReal (by linarith : d ≤ d + r / 2))
  · apply hball
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using
      (show r / 2 < r by linarith)

/-- Positive explicit curvature and distance bounds are equivalent to the
intrinsic almost-flat predicate; strictness prevents loss of threshold. -/
theorem iff_exists_pos_bounds (g : SmoothRiemannianMetric I M) (ε : ℝ) :
    g.AlmostFlatBound ε ↔
      ∃ K > 0, ∃ D > 0,
        (∀ x v w, LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K) ∧
        (∀ x y, riemannianEDistOf g x y ≤ ENNReal.ofReal D) ∧ K * D ^ 2 < ε := by
  refine ⟨exists_pos_bounds, ?_⟩
  rintro ⟨K, hK, D, hD, hsec, hdist, hsmall⟩
  have hdiam : riemannianEDiamOf g univ ≤ ENNReal.ofReal D :=
    (riemannianEDiamOf_le_iff g univ _).mpr (fun x _ y _ => hdist x y)
  have hreal := riemannianDiamOf_le_of_ediam_le g univ hD.le hdiam
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiam, K, hK.le, hsec, ?_⟩
  apply lt_of_le_of_lt _ hsmall
  gcongr
  exact ENNReal.toReal_nonneg

end DifferentialGeometry.SmoothRiemannianMetric.AlmostFlatBound
