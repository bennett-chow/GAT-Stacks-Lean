/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompactFlux

/-! # Weighted first-order cutoff flux bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded measurable weight and an actual gradient bound control the
absolute weighted flux by the L1 gradient norm. Compact support is unnecessary. -/
theorem integrable_weighted_gradient_pairing_and_bound
    (g : SmoothRiemannianMetric I M) {χ u h : M → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : AEStronglyMeasurable h (riemannianVolumeMeasure I M g))
    (hhB : ∀ x, |h x| ≤ B)
    (hχ : ∀ x, g.inner x (gradientFun g χ x) (gradientFun g χ x) ≤ A ^ 2)
    (hu : Integrable (fun x =>
      Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)))
      (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => h x * g.inner x (gradientFun g χ x) (gradientFun g u x)) μ ∧
    |∫ x, h x * g.inner x (gradientFun g χ x) (gradientFun g u x) ∂μ| ≤
      (B * A) * ∫ x, Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)) ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  have hb (x : M) : |h x * g.inner x (gradientFun g χ x) (gradientFun g u x)| ≤
      (B * A) * Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)) := by
    rw [abs_mul]
    have hp := abs_gradient_pairing_le_of_gradient_sq_le g (u := u) hA hχ x
    exact (mul_le_mul (hhB x) hp (abs_nonneg _) hB).trans_eq (by ring)
  have hi : Integrable (fun x => h x * g.inner x (gradientFun g χ x) (gradientFun g u x)) μ := by
    have hm : AEStronglyMeasurable
        (fun x => h x * g.inner x (gradientFun g χ x) (gradientFun g u x)) μ :=
      hh.mul (measurable_inner_gradientFun g χ u).aestronglyMeasurable
    apply (hu.const_mul (B * A)).mono' hm
    apply Eventually.of_forall
    intro x
    simpa only [Real.norm_eq_abs] using hb x
  refine ⟨hi, ?_⟩
  have hbound := integral_mono_ae hi.abs (hu.const_mul (B * A)) (Eventually.of_forall hb)
  rw [integral_const_mul] at hbound
  exact abs_integral_le_integral_abs.trans hbound

end RicciFlow.Analysis.Integration.ByParts
