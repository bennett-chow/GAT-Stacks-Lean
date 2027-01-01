/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.GradientEnergyDifference

/-! Quantitative stability of conditional Riemannian Dirichlet energies.
The comparison uses the actual gradient of the scalar difference and derives
the corrected energy bound from the input energy. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator
open RicciFlow.Analysis.Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- A quantitative comparison of the actual conditional gradient energies using
only the input energy and the energy of the actual scalar difference. -/
theorem conditional_normGradSq_energy_difference_sq_le
    (g : SmoothRiemannianMetric I M) {μ : Measure M} {U : Set M} (hU : IsOpen U)
    (hU0 : μ U ≠ 0)
    {f h : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hfi : IntegrableOn (normGradSqFun g f) U μ)
    (hwi : IntegrableOn (normGradSqFun g (fun y => h y - f y)) U μ)
    {F W : ℝ} (hF : (∫ x, normGradSqFun g f x ∂μ[|U]) ≤ F)
    (hW : (∫ x, normGradSqFun g (fun y => h y - f y) x ∂μ[|U]) ≤ W) :
    ((∫ x, normGradSqFun g h x ∂μ[|U]) - ∫ x, normGradSqFun g f x ∂μ[|U]) ^ 2 ≤
      2 * (3 * F + 2 * W) * W := by
  let P := μ[|U]
  have hrestrict : P.restrict U = P := by
    dsimp only [P, ProbabilityTheory.cond]
    rw [Measure.restrict_smul, Measure.restrict_restrict hU.measurableSet, inter_self]
  obtain ⟨hhi, henergy⟩ := average_normGradSq_le_input_add_difference g hU hf hh hfi hwi
  have hfic : Integrable (normGradSqFun g f) P :=
    hfi.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hhic : Integrable (normGradSqFun g h) P :=
    hhi.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hraw := (integrable_normGradSq_sub_and_energy_difference_le g hU hh hf
    hhic.integrableOn hfic.integrableOn).2
  simp only [hrestrict] at hraw
  let a := ∫ x, normGradSqFun g h x ∂P
  let b := ∫ x, normGradSqFun g f x ∂P
  let w := ∫ x, normGradSqFun g (fun y => h y - f y) x ∂P
  have hb0 : 0 ≤ b := integral_nonneg (normGradSqFun_nonneg g f)
  have hw0 : 0 ≤ w := integral_nonneg (normGradSqFun_nonneg g _)
  have hF0 : 0 ≤ F := hb0.trans hF
  have hW0 : 0 ≤ W := hw0.trans hW
  change a ≤ 2 * b + 2 * w at henergy
  change (a - b) ^ 2 ≤ 2 * (a + b) * w at hraw
  change (a - b) ^ 2 ≤ _
  have hcoef : 2 * (a + b) ≤ 2 * (3 * F + 2 * W) := by
    change b ≤ F at hF
    change w ≤ W at hW
    linarith only [henergy, hF, hW]
  exact hraw.trans ((mul_le_mul_of_nonneg_right hcoef hw0).trans
    (mul_le_mul_of_nonneg_left hW (by positivity)))

end RicciFlow.Analysis.Estimates
