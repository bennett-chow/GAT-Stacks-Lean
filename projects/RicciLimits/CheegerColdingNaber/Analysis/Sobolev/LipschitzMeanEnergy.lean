/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.GradientEnergyMeasurability

/-! Actual normalized energy bounds for intrinsic Lipschitz functions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Analysis.Sobolev.IntrinsicLp
  Analysis.Sobolev.Chart Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual mean gradient energy of an intrinsic Lipschitz function on any
set of finite volume is bounded by the square of its Lipschitz constant.
Zero-volume sets are allowed, using the standard real division convention. -/
theorem normalized_integral_normGradSq_le_lipschitz_sq
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0} {S : Set M}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hS : riemannianVolumeMeasure I M g S ≠ ⊤) :
    (∫ x in S, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) /
      (riemannianVolumeMeasure I M g).real S ≤ (L : ℝ) ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  have hi := integrableOn_normGradSq_lipschitz_of_measure_ne_top g hu hS
  have hc : IntegrableOn (fun _ : M => (L : ℝ) ^ 2) S μ := integrableOn_const hS
  have hbound (x : M) : normGradSqFun g u x ≤ (L : ℝ) ^ 2 := by
    have hh := grad_norm_le_lip_all g hu (x := x)
    have he := Real.sq_sqrt (normGradSqFun_nonneg g u x)
    have hs := Real.sqrt_nonneg (normGradSqFun g u x)
    change Real.sqrt (normGradSqFun g u x) ≤ L at hh
    nlinarith [L.coe_nonneg]
  have hb := integral_mono hi hc hbound
  rw [integral_const, smul_eq_mul] at hb
  simp only [measureReal_def, Measure.restrict_apply_univ] at hb
  change (∫ x in S, normGradSqFun g u x ∂μ) ≤ μ.real S * (L : ℝ) ^ 2 at hb
  change (∫ x in S, normGradSqFun g u x ∂μ) / μ.real S ≤ (L : ℝ) ^ 2
  by_cases hm : μ.real S = 0
  · simp only [hm, div_zero]
    exact sq_nonneg _
  · exact (div_le_iff₀ (lt_of_le_of_ne (measureReal_nonneg (μ := μ) (s := S))
      (Ne.symm hm))).mpr (by simpa only [mul_comm] using hb)
end DifferentialGeometry
