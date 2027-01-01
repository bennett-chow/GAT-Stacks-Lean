/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.WeightedFlux

/-! # First-order flux with an integrable weight -/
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

/-- Two bounded actual gradients control the flux paired with any integrable
signed weight. The weight need not be bounded or smooth. -/
theorem integrable_weight_flux_bound
    (g : SmoothRiemannianMetric I M) {χ h v : M → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχ : ∀ x, g.inner x (gradientFun g χ x) (gradientFun g χ x) ≤ A ^ 2)
    (hh : ∀ x, g.inner x (gradientFun g h x) (gradientFun g h x) ≤ B ^ 2)
    (hv : Integrable v (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => v x * g.inner x (gradientFun g χ x) (gradientFun g h x)) μ ∧
    |∫ x, v x * g.inner x (gradientFun g χ x) (gradientFun g h x) ∂μ| ≤
      (A * B) * ∫ x, |v x| ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  have hp (x : M) : |g.inner x (gradientFun g χ x) (gradientFun g h x)| ≤ A * B := by
    apply (abs_gradient_pairing_le_of_gradient_sq_le g hA hχ x).trans
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨hB, hh x⟩) hA
  have hb (x : M) : |v x * g.inner x (gradientFun g χ x) (gradientFun g h x)| ≤
      (A * B) * |v x| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hp x) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hm : AEStronglyMeasurable
      (fun x => v x * g.inner x (gradientFun g χ x) (gradientFun g h x)) μ :=
    hv.aestronglyMeasurable.mul (measurable_inner_gradientFun g χ h).aestronglyMeasurable
  have hi : Integrable
      (fun x => v x * g.inner x (gradientFun g χ x) (gradientFun g h x)) μ :=
    (hv.abs.const_mul (A * B)).mono' hm
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  refine ⟨hi, ?_⟩
  have hbint := integral_mono_ae hi.abs (hv.abs.const_mul (A * B))
    (Eventually.of_forall hb)
  rw [integral_const_mul] at hbint
  exact abs_integral_le_integral_abs.trans hbint

end RicciFlow.Analysis.Integration.ByParts
