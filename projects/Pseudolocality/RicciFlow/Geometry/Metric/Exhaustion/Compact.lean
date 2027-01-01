/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Approximation
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import Mathlib.Topology.Maps.Proper.Basic

/-! # Smooth distance exhaustions on compact manifolds in every dimension -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The compact static case of smooth distance exhaustion needs no curvature
or positive-dimension hypothesis. One constant function has the required additive
distance comparison and vanishing gradient and Hessian for every smooth metric. -/
theorem exists_compact_smooth_distance_exhaustion
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, 1 + (riemannianEDistOf g p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf g p x).toReal) ∧
      (∀ q : SmoothRiemannianMetric I M, ∀ x, gradientFun q ρ x = 0) ∧
      (∀ q : SmoothRiemannianMetric I M, ∀ x, hessFun q ρ x = 0) := by
  have hd : Continuous (fun x => (riemannianEDistOf g p x).toReal) :=
    continuous_iff_continuousAt.mpr fun x =>
      (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g p x)).comp
        (continuous_riemannianEDist g p).continuousAt
  obtain ⟨R, hR⟩ := (isCompact_univ.image hd).bddAbove
  let C := 1 + max 0 R
  have hC : 1 ≤ C := by dsimp only [C]; linarith [le_max_left (0 : ℝ) R]
  refine ⟨C, hC, fun _ => C, contMDiff_const, continuous_const.isProperMap, ?_, ?_, ?_⟩
  · intro x
    have hx : (riemannianEDistOf g p x).toReal ≤ R := hR (mem_image_of_mem _ (mem_univ x))
    constructor
    · dsimp only [C]
      linarith [le_max_right (0 : ℝ) R]
    · linarith [ENNReal.toReal_nonneg (a := riemannianEDistOf g p x)]
  · intro q x
    exact gradientFun_const q C x
  · intro q x
    have hz : hessFun q (fun _ : M => (0 : ℝ)) x = 0 := by
      have hh := congrFun (hessFun_smul q 0 (fun _ : M => (1 : ℝ))) x
      change hessFun q (0 : M → ℝ) x = 0
      simpa using hh
    have hh := DifferentialGeometry.Geometry.Connection.hessFun_add_const q C
      (U := univ) (f := fun _ : M => (0 : ℝ)) isOpen_univ contMDiffOn_const (mem_univ x)
    simpa only [add_zero, hz] using hh

end RicciFlow.Geometry.Metric
