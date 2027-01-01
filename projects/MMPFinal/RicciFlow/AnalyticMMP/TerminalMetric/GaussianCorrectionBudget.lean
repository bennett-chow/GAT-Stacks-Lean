/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianComparisonField
import RicciFlow.Geometry.Measure.PlaneDivergenceBudget
import RicciFlow.Geometry.Measure.HessianCorrectionModelEnergy

/-!
# Actual Gaussian correction energy from calibration errors

The correction is the exact covariant expression for the original
profile, and the comparison is the constructed Gaussian field. Six
actual L2 coordinate/score errors and two covariant-acceleration energies
control their squared difference. No finite measure is required.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
/-- Actual calibration and acceleration energies control the Gaussian correction-field error. -/
theorem gaussianCorrection_energy_error_budget
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (s : ℝ) (μ : Measure M) {C A : ℝ}
    (hcoef : ∀ x,
      |deriv (fun u => gaussianPlaneProfile a b s (u, Y x)) (X x)| ≤ C ∧
      |deriv (fun u => gaussianPlaneProfile a b s (X x, u)) (Y x)| ≤ C ∧
      |gaussianPlaneProfile a b s (X x, Y x)| ≤ C)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
    (hBX : MemLp (fun x => mvfderiv I X x (B x) - 1) 2 μ)
    (hBY : MemLp (fun x => mvfderiv I Y x (B x)) 2 μ)
    (hBs : MemLp (fun x => weightedDivergence g m B x + X x / 2) 2 μ)
    (hKX : MemLp (fun x => mvfderiv I X x (K x)) 2 μ)
    (hKY : MemLp (fun x => mvfderiv I Y x (K x) - 1) 2 μ)
    (hKs : MemLp (fun x => weightedDivergence g m K x + Y x / 2) 2 μ)
    (hcB : Integrable (fun x => g.inner x ((LeviCivita g).toFun B x (B x))
      ((LeviCivita g).toFun B x (B x))) μ)
    (hcK : Integrable (fun x => g.inner x ((LeviCivita g).toFun K x (K x))
      ((LeviCivita g).toFun K x (K x))) μ) :
    let w := fun x => gaussianPlaneProfile a b s (X x, Y x)
    let Q : (x : M) → TangentSpace I x := fun x => (1 / 2 : ℝ) •
      (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
        w x • ((LeviCivita g).toFun B x (B x))) +
       ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
        w x • ((LeviCivita g).toFun K x (K x))))
    let V := gaussianComparisonField ha hb hX hY B K s
    Integrable (fun x => g.inner x (Q x - V x) (Q x - V x)) μ ∧
      (∫ x, g.inner x (Q x - V x) (Q x - V x) ∂μ) ≤
      3 * A ^ 2 * C ^ 2 *
        (((∫ x, (mvfderiv I X x (B x) - 1) ^ 2 ∂μ) +
          (∫ x, (mvfderiv I Y x (B x)) ^ 2 ∂μ) +
          (∫ x, (weightedDivergence g m B x + X x / 2) ^ 2 ∂μ)) +
         ((∫ x, (mvfderiv I X x (K x)) ^ 2 ∂μ) +
          (∫ x, (mvfderiv I Y x (K x) - 1) ^ 2 ∂μ) +
          (∫ x, (weightedDivergence g m K x + Y x / 2) ^ 2 ∂μ))) +
      C ^ 2 * ((∫ x, g.inner x ((LeviCivita g).toFun B x (B x))
          ((LeviCivita g).toFun B x (B x)) ∂μ) +
        (∫ x, g.inner x ((LeviCivita g).toFun K x (K x))
          ((LeviCivita g).toFun K x (K x)) ∂μ)) := by
  have hF : ContDiff ℝ ∞ (gaussianPlaneProfile a b s) :=
    (contDiff_gaussianPlaneProfile ha hb).comp (contDiff_const.prodMk contDiff_id)
  let w : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile a b s (X x, Y x),
      hF.contMDiff.comp (hX.prodMk_space hY)⟩
  let p : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile (deriv a) b s (X x, Y x),
      ((contDiff_gaussianPlaneProfile (contDiff_infty_iff_deriv.mp ha).2 hb).comp
        (contDiff_const.prodMk contDiff_id)).contMDiff.comp (hX.prodMk_space hY)⟩
  let q : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile a (deriv b) s (X x, Y x),
      ((contDiff_gaussianPlaneProfile ha (contDiff_infty_iff_deriv.mp hb).2).comp
        (contDiff_const.prodMk contDiff_id)).contMDiff.comp (hX.prodMk_space hY)⟩
  have h₁ := integrable_plane_divergence_error_sq_and_integral_le g m B hX hY hF 1 0 μ
    hcoef hBX (by simpa only [sub_zero] using hBY)
    (by simpa only [one_mul, zero_mul, add_zero] using hBs)
  have h₂ := integrable_plane_divergence_error_sq_and_integral_le g m K hX hY hF 0 1 μ
    hcoef (by simpa only [sub_zero] using hKX) hKY
    (by simpa only [one_mul, zero_mul, zero_add] using hKs)
  dsimp only at h₁ h₂
  simp only [one_mul, zero_mul, add_zero, sub_zero] at h₁
  simp only [one_mul, zero_mul, zero_add, sub_zero] at h₂
  have hx (x : M) :
      deriv (fun u => gaussianPlaneProfile a b s (u, Y x)) (X x) -
        X x / 2 * gaussianPlaneProfile a b s (X x, Y x) = p x :=
    driftDerivative_x_gaussianPlaneProfile (ha.differentiable (by simp)) s (X x) (Y x)
  have hy (x : M) :
      deriv (fun u => gaussianPlaneProfile a b s (X x, u)) (Y x) -
        Y x / 2 * gaussianPlaneProfile a b s (X x, Y x) = q x :=
    driftDerivative_y_gaussianPlaneProfile (hb.differentiable (by simp)) s (X x) (Y x)
  simp_rw [hx] at h₁
  simp_rw [hy] at h₂
  have hi := integrable_pairedHessianCorrection_sub_model_energy
    g hm hm0 w p q B K μ (fun x => (hcoef x).2.2) hB hK h₁.1 h₂.1 hcB hcK
  refine ⟨hi.1, hi.2.trans ?_⟩
  have hbudget := mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) (sq_nonneg A)
  apply (add_le_add hbudget (le_refl
    (C ^ 2 * ((∫ x, g.inner x ((LeviCivita g).toFun B x (B x))
      ((LeviCivita g).toFun B x (B x)) ∂μ) +
      (∫ x, g.inner x ((LeviCivita g).toFun K x (K x))
        ((LeviCivita g).toFun K x (K x)) ∂μ))))).trans_eq
  ring
end AnalyticMMP.TerminalMetric
