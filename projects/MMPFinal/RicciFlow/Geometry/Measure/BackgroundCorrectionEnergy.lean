/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.GradientWeightedEnergy
import RicciFlow.Geometry.Measure.HessianCorrectionFieldEnergy

/-!
# Background correction energy for the positive density floor

With one gradient field and one divergence-free field, the actual
constant-profile correction has finite energy controlled by Hessian,
normalized-density and acceleration energies. No coordinate moment
bound, finite source mass or capacity hypothesis is needed here.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
/-- Hessian and density energies control the correction for the constant profile. -/
theorem integrable_backgroundCorrection_energy
    (g : SmoothRiemannianMetric I M) (μ : Measure M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (X : C^∞⟮I, M; ℝ⟯) (K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A : ℝ}
    (hX : ∀ x, g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
    (hKd : ∀ x, divergence (LeviCivita g) K x = 0)
    (hH : Integrable (fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)) μ)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) μ)
    (hcB : Integrable (fun x =>
      g.inner x ((LeviCivita g).toFun (gradG g X) x (gradG g X x))
        ((LeviCivita g).toFun (gradG g X) x (gradG g X x))) μ)
    (hcK : Integrable (fun x => g.inner x ((LeviCivita g).toFun K x (K x))
      ((LeviCivita g).toFun K x (K x))) μ) :
    let B := gradG g X
    let Q := fun x => (1 / 2 : ℝ) •
      ((weightedDivergence g m B x • B x + (LeviCivita g).toFun B x (B x)) +
        (weightedDivergence g m K x • K x + (LeviCivita g).toFun K x (K x)))
    Integrable (fun x => g.inner x (Q x) (Q x)) μ ∧
      (∫ x, g.inner x (Q x) (Q x) ∂μ) ≤
        4 * A ^ 2 * (Module.finrank ℝ E : ℝ) *
          (∫ x, normSq0S g x 2
            (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂μ) +
        6 * A ^ 4 * (∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂μ) +
        ((∫ x, g.inner x ((LeviCivita g).toFun B x (B x))
          ((LeviCivita g).toFun B x (B x)) ∂μ) +
          (∫ x, g.inner x ((LeviCivita g).toFun K x (K x))
            ((LeviCivita g).toFun K x (K x)) ∂μ)) := by
  let w : C^∞⟮I, M; ℝ⟯ := ⟨fun _ => (1 : ℝ), contMDiff_const⟩
  have hw (x : M) : w x = 1 := rfl
  have hdw (x : M) (v : TangentSpace I x) : mvfderiv I w x v = 0 := by
    simp [w, mvfderiv_const]
  have hBw : Integrable (fun x => (mvfderiv I w x (gradG g X x)) ^ 2) μ := by
    simp [hdw]
  have hKw : Integrable (fun x => (mvfderiv I w x (K x)) ^ 2) μ := by
    simp [hdw]
  have hg (x : M) : gradG g X x = gradientFun g X x := by
    rw [grad_g_apply]
    rfl
  have hB (x : M) : g.inner x (gradG g X x) (gradG g X x) ≤ A ^ 2 := by
    simpa only [hg] using hX x
  have hBd := integrable_gradient_weightedDivergence_sq_of_hessian_energy g μ hm hm0 X hX hH hmE
  have hKdE := integrable_weightedDivergence_sq_of_divergence_zero g μ hm hm0 K hK hKd hmE
  have ht := integrable_pairedHessianCorrection_energy g hm hm0 w (gradG g X) K μ (W := 1)
    (fun x => by simp only [hw, abs_one, le_refl]) hB hK hBw hKw hBd.1 hKdE.1 hcB hcK
  simp only [hw, hdw, zero_add, one_mul, one_smul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero, add_zero, mul_zero, one_pow, mul_one] at ht
  refine ⟨ht.1, ht.2.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (add_le_add hBd.2 hKdE.2)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg A))
  nlinarith
end DifferentialGeometry.Geometry.Operator
