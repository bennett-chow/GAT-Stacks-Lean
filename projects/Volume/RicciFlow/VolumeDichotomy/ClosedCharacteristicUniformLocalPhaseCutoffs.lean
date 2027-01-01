/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicLocalPhaseCutoff
import RicciFlow.VolumeDichotomy.ClosedCharacteristicRadiusPhaseBudget

/-! # One cutoff constant before all radii and tangent directions -/
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The partition construction keeps the given metric and radius. Its one
constant precedes every radius and point, so the same cutoffs can be used on
all bounded time bands and along any prescribed vector field. -/
theorem exists_uniform_joint_radius_cutoffs_of_normalized_local_phase
    (G : SmoothRiemannianMetric I M) (R : M → ℝ≥0∞)
    (localPhase : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x : M,
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∀ δ : ℝ, 0 < δ → ∃ u : M → ℝ,
          ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
          (∀ y ∈ U, |u y - characteristicRadiusPhase r (R y)| ≤ δ) ∧
          ∀ y ∈ U, ∀ v : TangentSpace I y,
            |mvfderiv I u y v| ≤ (28/r^2) * Real.sqrt (G.inner y v v)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∃ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) ∧
      (∀ x, ENNReal.ofReal (2*r) ≤ R x → χ x = 1) ∧
      ∀ x, ∀ v : TangentSpace I x,
        |mvfderiv I χ x v| ≤ (D/r^2) * Real.sqrt (G.inner x v v) := by
  refine ⟨28 * Closing.splittingTrajectorySpatialCutoffConstant, ?_, ?_⟩
  · exact mul_nonneg (by norm_num)
      Closing.splittingTrajectorySpatialCutoffConstant_pos.le
  · intro r hr
    obtain ⟨χ, smooth, unit, low, high, bound⟩ :=
      exists_joint_radius_cutoff_of_local_phase_approximation G R hr.1 (28/r^2)
        (one_le_normalized_joint_radius_phase_budget_four hr.1 hr.2.le) (localPhase r hr)
    refine ⟨χ, smooth, unit, low, high, ?_⟩
    intro x v
    convert bound x v using 1
    ring
end RicciFlow.VolumeDichotomy
