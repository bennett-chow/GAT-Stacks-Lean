/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm
import Mathlib.Topology.Order.LiminfLimsup

/-! Actual Ricci tensor norm decay implies the global and eventual lower bounds
needed by normalized measured compactness. Initial terms are retained. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Curvature
open Bundle Manifold Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Vanishing dimension-weighted Ricci norm bounds give one global lower bound and
every positive-parameter lower bound eventually, including dimension one. -/
theorem ricci_lower_bounds_of_norm_decay
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (hzero : Tendsto r atTop (𝓝 0))
    (hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r i ^ 2) :
    (∃ q : ℝ, 0 ≤ q ∧ ∀ i, Riemannian.BonnetMyers.RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) ∧
    (∀ q : ℝ, 0 < q → ∀ᶠ i in atTop, Riemannian.BonnetMyers.RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) := by
  have hbound (i : ℕ) (q : ℝ) (hiq : r i ≤ q) :
      Riemannian.BonnetMyers.RicciBoundedBelow (g i)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    have hs : r i ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (hr i) hiq 2
    have hc := ricciBoundedBelow_of_metricRicci_norm_le (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)
      (fun x => (hRic i x).trans (mul_le_mul_of_nonneg_left hs (by positivity)))
    simpa only [mul_neg] using hc
  constructor
  · obtain ⟨B, hB⟩ := hzero.bddAbove_range
    exact ⟨max B 0, le_max_right _ _, fun i =>
      hbound i _ ((hB (Set.mem_range_self i)).trans (le_max_left _ _))⟩
  · intro q hq
    filter_upwards [hzero.eventually_lt_const hq] with i hi
    exact hbound i q hi.le
end DifferentialGeometry.Geometry.Curvature
