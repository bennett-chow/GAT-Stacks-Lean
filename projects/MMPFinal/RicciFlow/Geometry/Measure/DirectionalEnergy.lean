/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CutoffEnergy
import RicciFlow.Geometry.Operator.PlaneComposition

/-!
# Squared directional energy from gradient energy

Bounded directions control squared derivatives of smooth scalar functions.
This provides the profile-derivative energies used in terminal transfer.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- A bounded direction converts gradient energy into squared derivative energy. -/
theorem integrable_directionalDerivative_sq_of_energy
    (g : SmoothRiemannianMetric I M) (μ : Measure M) (φ : C^∞⟮I, M; ℝ⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A : ℝ} (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hφ : Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x)) μ) :
    Integrable (fun x => (mvfderiv I φ x (B x)) ^ 2) μ ∧
      (∫ x, (mvfderiv I φ x (B x)) ^ 2 ∂μ) ≤
        A ^ 2 * (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂μ) := by
  have hd := hφ.const_mul (A ^ 2)
  have hb (x : M) := directionalDerivative_sq_le_energy g φ x (B x) (hB x)
  have hi : Integrable (fun x => (mvfderiv I φ x (B x)) ^ 2) μ := by
    have hs := ((contMDiff_directionalDerivative φ.contMDiff B).pow 2).continuous
    apply hd.mono' hs.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_sq] using hb x
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, A ^ 2 * g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂μ :=
      integral_mono hi hd hb
    _ = _ := integral_const_mul _ _
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Coordinate gradient energies and bounded profile partials control directional energy. -/
theorem integrable_planeProfile_directional_sq
    (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (X Y : C^∞⟮I, M; ℝ⟯) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A Cx Cy : ℝ} (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hFx : ∀ x, |deriv (fun u => F (u, Y x)) (X x)| ≤ Cx)
    (hFy : ∀ x, |deriv (fun u => F (X x, u)) (Y x)| ≤ Cy)
    (hXe : Integrable (fun x => g.inner x (gradientFun g X x) (gradientFun g X x)) μ)
    (hYe : Integrable (fun x => g.inner x (gradientFun g Y x) (gradientFun g Y x)) μ) :
    Integrable (fun x => (mvfderiv I (fun y => F (X y, Y y)) x (B x)) ^ 2) μ ∧
      (∫ x, (mvfderiv I (fun y => F (X y, Y y)) x (B x)) ^ 2 ∂μ) ≤
        2 * A ^ 2 * (Cx ^ 2 *
          (∫ x, g.inner x (gradientFun g X x) (gradientFun g X x) ∂μ) +
          Cy ^ 2 * (∫ x, g.inner x (gradientFun g Y x) (gradientFun g Y x) ∂μ)) := by
  let w : C^∞⟮I, M; ℝ⟯ := ⟨fun y => F (X y, Y y),
    hF.contMDiff.comp (X.contMDiff.prodMk_space Y.contMDiff)⟩
  let R : M → ℝ := fun x => 2 * A ^ 2 *
    (Cx ^ 2 * g.inner x (gradientFun g X x) (gradientFun g X x) +
      Cy ^ 2 * g.inner x (gradientFun g Y x) (gradientFun g Y x))
  have hb (x : M) : (mvfderiv I w x (B x)) ^ 2 ≤ R x := by
    have hx := directionalDerivative_sq_le_energy g X x (B x) (hB x)
    have hy := directionalDerivative_sq_le_energy g Y x (B x) (hB x)
    have hcx : (deriv (fun u => F (u, Y x)) (X x)) ^ 2 ≤ Cx ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
        ((abs_nonneg _).trans (hFx x))).2 (hFx x)
    have hcy : (deriv (fun u => F (X x, u)) (Y x)) ^ 2 ≤ Cy ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
        ((abs_nonneg _).trans (hFy x))).2 (hFy x)
    have hpx := mul_le_mul hcx hx (sq_nonneg (mvfderiv I X x (B x))) (sq_nonneg Cx)
    have hpy := mul_le_mul hcy hy (sq_nonneg (mvfderiv I Y x (B x))) (sq_nonneg Cy)
    have hc := mvfderiv_plane_comp_apply
      (X.contMDiff.mdifferentiable (by simp) x)
      (Y.contMDiff.mdifferentiable (by simp) x)
      (hF.differentiable (by simp) _) (B x)
    change mvfderiv I w x (B x) = _ at hc
    rw [hc]
    have hs : (deriv (fun u => F (u, Y x)) (X x) * mvfderiv I X x (B x) +
        deriv (fun u => F (X x, u)) (Y x) * mvfderiv I Y x (B x)) ^ 2 ≤
      2 * ((deriv (fun u => F (u, Y x)) (X x) * mvfderiv I X x (B x)) ^ 2 +
        (deriv (fun u => F (X x, u)) (Y x) * mvfderiv I Y x (B x)) ^ 2) := add_sq_le
    dsimp only [R]
    nlinarith only [hpx, hpy, hs]
  have h₁ := hXe.const_mul (Cx ^ 2)
  have h₂ := hYe.const_mul (Cy ^ 2)
  have hR : Integrable R μ := by
    convert (h₁.add h₂).const_mul (2 * A ^ 2) using 1
  have hs := ((contMDiff_directionalDerivative w.contMDiff B).pow 2).continuous
  have hi : Integrable (fun x => (mvfderiv I w x (B x)) ^ 2) μ := by
    apply hR.mono' hs.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_sq] using hb x
  refine ⟨hi, (integral_mono hi hR hb).trans_eq ?_⟩
  dsimp only [R]
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, integral_const_mul]
end DifferentialGeometry.Geometry.Operator

