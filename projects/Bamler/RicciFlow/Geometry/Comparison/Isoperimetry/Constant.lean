/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.IsoperimetricFactor

/-! # Exact conversion between a positive isoperimetric constant and the defect convention -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Integration.Measure RicciFlow.Geometry.Manifold
open RicciFlow.Analysis.Rearrangement
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison.Isoperimetry

/-- Positive dimension makes the exact source Euclidean constant positive. -/
theorem euclideanConstant_toReal_pos {n : ℕ} (hn : 0 < n) :
    0 < (euclideanConstant n).toReal := by
  rw [euclideanConstant_toReal]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) (real_unitBall_volume_pos n)

/-- Every real constant is recovered exactly by its relative-defect expression. -/
theorem sourceCoefficient_of_constant {n : ℕ} (hn : 0 < n) (K : ℝ) :
    ENNReal.ofReal (1 - (1 - K / (euclideanConstant n).toReal)) * euclideanConstant n =
      ENNReal.ofReal K := by
  rw [show 1 - (1 - K / (euclideanConstant n).toReal) =
    K / (euclideanConstant n).toReal by ring,
    ENNReal.ofReal_div_of_pos (euclideanConstant_toReal_pos hn),
    ENNReal.ofReal_toReal (euclideanConstant_ne_top n)]
  exact ENNReal.div_mul_cancel
    (ne_of_gt (ENNReal.toReal_pos_iff.mp (euclideanConstant_toReal_pos hn)).1)
    (euclideanConstant_ne_top n)

/-- The reciprocal squared relative factor is the exact energy-loss constant. -/
theorem isoperimetricFactor_inv_sq {n : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    (isoperimetricFactor n K ^ 2)⁻¹ =
      ((euclideanConstant n).toReal / K) ^ (2 / (n : ℝ)) := by
  have hp : 0 ≤ K / (euclideanConstant n).toReal := div_nonneg hK ENNReal.toReal_nonneg
  rw [← inv_div, Real.inv_rpow hp]
  congr 1
  rw [show (2 : ℝ) / (n : ℝ) = (1 / (n : ℝ)) * (2 : ℕ) by push_cast; ring,
    Real.rpow_mul_natCast hp]
  rfl

/-- The smooth connected test inequality with an arbitrary positive constant
is exactly the source defect convention; negative defects are allowed. -/
theorem smoothTestIsoperimetryOn_of_constant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hn : 0 < Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K) {U : Set M}
    (hiso : ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
      IsCompact (closure Ω) → closure Ω ⊆ U →
      ENNReal.ofReal K * (Integral.Measure.riemannianVolumeMeasure I M g Ω) ^
        (Module.finrank ℝ E - 1) ≤ boundaryArea g Ω ^ Module.finrank ℝ E) :
    1 - K / (euclideanConstant (Module.finrank ℝ E)).toReal < 1 ∧
    SmoothTestIsoperimetryOn g (1 - K / (euclideanConstant (Module.finrank ℝ E)).toReal) U := by
  refine ⟨sub_lt_self _ (div_pos hK (euclideanConstant_toReal_pos hn)), ?_⟩
  intro Ω ho hp hr hc hU
  unfold IsoperimetricInequality
  rw [sourceCoefficient_of_constant hn K]
  exact hiso Ω ho hp hr hc hU

end RicciFlow.Geometry.Comparison.Isoperimetry
