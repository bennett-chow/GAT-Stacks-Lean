/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.DirectionalEnergy
import RicciFlow.Analysis.Integration.ProductEnergy
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

/-!
# Laplacian-profile pairings from quadratic energies

The actual scalar Laplacian and directional derivative have an integrable
product controlled by their two quadratic energies. Bounded direction
converts the profile-gradient energy into the directional energy.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
/-- Laplacian energy and a bounded direction control the actual Laplacian-profile product. -/
theorem integrable_laplacian_mul_directionalDerivative_of_energy
    (g : SmoothRiemannianMetric I M) (X w : C^∞⟮I, M; ℝ⟯)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    {A : ℝ} (hV : ∀ x, g.inner x (V x) (V x) ≤ A ^ 2)
    (hX : Integrable (fun x => (ΔG g X x) ^ 2) μ)
    (hw : Integrable (fun x => g.inner x (gradientFun g w x) (gradientFun g w x)) μ) :
    Integrable (fun x => ΔG g X x * mvfderiv I w x (V x)) μ ∧
    (∫ x, |ΔG g X x * mvfderiv I w x (V x)| ∂μ) ≤
      Real.sqrt (∫ x, (ΔG g X x) ^ 2 ∂μ) *
      Real.sqrt (A ^ 2 * (∫ x, g.inner x (gradientFun g w x) (gradientFun g w x) ∂μ)) := by
  have hd := integrable_directionalDerivative_sq_of_energy g μ w V hV hw
  have hs := ((Δ_g_contMDiff g X).mul (contMDiff_directionalDerivative w.contMDiff V)).continuous
  have hi := integrable_and_integral_abs_le_sqrt_mul_of_sq_le
    hs.measurable.aestronglyMeasurable hX hd.1
    (Filter.Eventually.of_forall fun x => sq_nonneg (ΔG g X x))
    (Filter.Eventually.of_forall fun x => sq_nonneg (mvfderiv I w x (V x)))
    (Filter.Eventually.of_forall fun x => le_of_eq (mul_pow (ΔG g X x)
      (mvfderiv I w x (V x)) 2))
  refine ⟨hi.1, hi.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd.2) (Real.sqrt_nonneg _)
end DifferentialGeometry.Geometry.Operator

