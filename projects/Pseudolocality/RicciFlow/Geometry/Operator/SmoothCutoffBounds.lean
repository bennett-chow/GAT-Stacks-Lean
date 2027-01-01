/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Actual derivative bounds for a smooth cutoff of a supplied smooth exhaustion -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator

private theorem deriv_profile_div {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (A z : ℝ) :
    deriv (fun s => η (s / A)) z = deriv η (z / A) / A := by
  have hd := ((hη.differentiable (by decide) (z / A)).hasDerivAt.comp z
    ((hasDerivAt_id z).div_const A)).deriv
  simpa only [Function.comp_def, id_eq, one_div, one_mul, div_eq_mul_inv] using hd

private theorem second_deriv_profile_div {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (A z : ℝ) :
    deriv (deriv (fun s => η (s / A))) z = deriv (deriv η) (z / A) / A ^ 2 := by
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have heq : deriv (fun s => η (s / A)) = fun s => deriv η (s / A) / A := by
    funext s
    exact deriv_profile_div hη A s
  rw [heq, deriv_div_const, deriv_profile_div hη']
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A supplied smooth exhaustion with bounded actual gradient and Laplacian
produces the precise inverse-radius cutoff derivative bounds. This is the chain
rule step, and does not assume or prove existence of that exhaustion. -/
theorem smooth_cutoff_gradient_laplacian_bounds_at
    (g : SmoothRiemannianMetric I M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {D G L A : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hA : 1 ≤ A)
    (x : M) (hη₁ : |deriv η (ρ x / A)| ≤ D)
    (hη₂ : |deriv (deriv η) (ρ x / A)| ≤ D)
    (hgrad : ∀ x, g.inner x (gradientFun g ρ x) (gradientFun g ρ x) ≤ G ^ 2)
    (hΔ : ∀ x, |laplacian (LeviCivita g) g ρ x| ≤ L) :
    let χ := fun y => η (ρ y / A)
    Real.sqrt (g.inner x (gradientFun g χ x) (gradientFun g χ x)) ≤ D * G / A ∧
    |laplacian (LeviCivita g) g χ x| ≤ D * (L + G ^ 2) / A := by
  let ψ := fun s : ℝ => η (s / A)
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hψ : ContDiff ℝ ∞ ψ := hη.comp (contDiff_id.div_const A)
  have hψ' : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hd₁ : |deriv ψ (ρ x)| ≤ D / A := by
    rw [deriv_profile_div hη, abs_div, abs_of_pos hA0]
    exact div_le_div_of_nonneg_right hη₁ hA0.le
  have hd₂ : |deriv (deriv ψ) (ρ x)| ≤ D / A ^ 2 := by
    rw [second_deriv_profile_div hη, abs_div, abs_of_nonneg (sq_nonneg A)]
    exact div_le_div_of_nonneg_right hη₂ (sq_nonneg A)
  have hgradEq := gradientFun_comp g (hψ.differentiable (by decide) (ρ x))
    (hρ.mdifferentiable (by decide) x)
  have hinner : g.inner x (gradientFun g (fun y => ψ (ρ y)) x)
      (gradientFun g (fun y => ψ (ρ y)) x) =
      deriv ψ (ρ x) ^ 2 * g.inner x (gradientFun g ρ x) (gradientFun g ρ x) := by
    rw [hgradEq]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hdSq : deriv ψ (ρ x) ^ 2 ≤ (D / A) ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (div_nonneg hD hA0.le)).mpr hd₁
    simpa only [sq_abs] using hh
  have hnorm : g.inner x (gradientFun g (fun y => ψ (ρ y)) x)
      (gradientFun g (fun y => ψ (ρ y)) x) ≤ (D * G / A) ^ 2 := by
    rw [hinner]
    exact (mul_le_mul hdSq (hgrad x) (metric_inner_self_nonneg g x _)
      (sq_nonneg _)).trans_eq (by ring)
  refine ⟨(Real.sqrt_le_iff).mpr ⟨by positivity, hnorm⟩, ?_⟩
  change |laplacian (LeviCivita g) g (fun y => ψ (ρ y)) x| ≤ _
  rw [laplacian_comp (LeviCivita g) g (hψ.differentiable (by decide))
    (hψ'.differentiable (by decide) (ρ x)) (hρ.mdifferentiable (by decide))
    (gradientFun_mdiffAt g hρ x)]
  have hq0 := metric_inner_self_nonneg g x (gradientFun g ρ x)
  have hsmall : D / A ^ 2 ≤ D / A :=
    div_le_div_of_nonneg_left hD hA0 (by nlinarith)
  calc
    _ ≤ |deriv ψ (ρ x)| * |laplacian (LeviCivita g) g ρ x| +
        |deriv (deriv ψ) (ρ x)| * g.inner x (gradientFun g ρ x) (gradientFun g ρ x) := by
      simpa only [abs_mul, abs_of_nonneg hq0] using abs_add_le
        (deriv ψ (ρ x) * laplacian (LeviCivita g) g ρ x)
        (deriv (deriv ψ) (ρ x) * g.inner x (gradientFun g ρ x) (gradientFun g ρ x))
    _ ≤ (D / A) * L + (D / A ^ 2) * G ^ 2 :=
      add_le_add (mul_le_mul hd₁ (hΔ x) (abs_nonneg _) (by positivity))
        (mul_le_mul hd₂ (hgrad x) hq0 (by positivity))
    _ ≤ (D / A) * L + (D / A) * G ^ 2 := by
      gcongr
    _ = D * (L + G ^ 2) / A := by ring

/-- A supplied smooth exhaustion with bounded actual gradient and Laplacian
produces the precise inverse-radius cutoff derivative bounds. This is the chain
rule step, and does not assume or prove existence of that exhaustion. -/
theorem smooth_cutoff_gradient_laplacian_bounds
    (g : SmoothRiemannianMetric I M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {D G L A : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hA : 1 ≤ A)
    (hη₁ : ∀ s, |deriv η s| ≤ D) (hη₂ : ∀ s, |deriv (deriv η) s| ≤ D)
    (hgrad : ∀ x, g.inner x (gradientFun g ρ x) (gradientFun g ρ x) ≤ G ^ 2)
    (hΔ : ∀ x, |laplacian (LeviCivita g) g ρ x| ≤ L) (x : M) :
    let χ := fun y => η (ρ y / A)
    Real.sqrt (g.inner x (gradientFun g χ x) (gradientFun g χ x)) ≤ D * G / A ∧
    |laplacian (LeviCivita g) g χ x| ≤ D * (L + G ^ 2) / A :=
  smooth_cutoff_gradient_laplacian_bounds_at g hρ hη hD hG hA x
    (hη₁ _) (hη₂ _) hgrad hΔ

end RicciFlow.Geometry.Operator
