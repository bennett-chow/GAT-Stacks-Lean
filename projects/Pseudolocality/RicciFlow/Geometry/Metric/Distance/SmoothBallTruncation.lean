/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Distance.CompleteBallCutoffs
import RicciFlow.Geometry.Manifold.RegularDomain.CompactSublevel
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # Smooth compact truncations on growing complete reference balls -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Smooth compact cutoffs equal to one on growing complete reference
balls. No gradient or Hessian bound is asserted for these truncations. -/
theorem exists_smooth_complete_ball_truncations
    (q : SmoothRiemannianMetric I M) (hq : RiemannianMetricComplete q) (o : M) :
    ∃ χ : ℕ → M → ℝ,
      (∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ j)) ∧
      (∀ j, HasCompactSupport (χ j)) ∧
      (∀ j x, χ j x ∈ Icc 0 1) ∧
      (∀ (j : ℕ) x, (riemannianEDistOf q o x).toReal ≤ (j : ℝ) + 1 → χ j x = 1) ∧
      (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) := by
  have he (j : ℕ) := RicciFlow.Geometry.Manifold.exists_smooth_compact_cutoff (I := I)
    (hq.closedEBall_isCompact o ((j : ℝ) + 1)) isOpen_univ (subset_univ _)
  choose χ hχ hc hs hone hrange using he
  have hball (j : ℕ) (x : M) (hx : (riemannianEDistOf q o x).toReal ≤ (j : ℝ) + 1) :
      χ j x = 1 := by
    apply (hone j).self_of_nhdsSet x
    exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top q o x)
      (by positivity)).mpr hx
  refine ⟨χ, hχ, hc, hrange, hball, ?_⟩
  intro x
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_gt (riemannianEDistOf q o x).toReal
  filter_upwards [eventually_ge_atTop N] with j hj
  symm
  apply hball j x
  have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
  linarith only [hN, hNj]

end RicciFlow.Geometry.Metric
