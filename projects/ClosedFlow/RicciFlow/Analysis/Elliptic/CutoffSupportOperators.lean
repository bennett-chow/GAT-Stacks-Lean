/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.AffineCutoffProfile
import RicciFlow.Analysis.Elliptic.LocalBochner
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Actual differential bounds for a smooth distance-cutoff support -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.CutoffProfile
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Compose the actual smooth cutoff profile with a smooth distance support.
The gradient and Laplacian estimates follow from the actual chain rules and
profile bounds, with explicit scale dependence. -/
theorem cutoff_support_operator_bounds (g : SmoothRiemannianMetric I M)
    {ρ : M → ℝ} {x : M} (hρ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x)
    (hρgrad : g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1)
    {L a Csq : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (b : ℝ)
    (hρlap : laplacian (LeviCivita g) g ρ x ≤ L)
    (hsq : ∀ z : ℝ, deriv value z ^ 2 ≤ Csq * value z) :
    let η := fun y => value (a * ρ y + b)
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ η x ∧
      g.inner x (gradientFun g η x) (gradientFun g η x) ≤ a ^ 2 * Csq * η x ∧
      -(a * derivBound * L + a ^ 2 * derivBound) ≤ laplacian (LeviCivita g) g η x := by
  let φ := fun z : ℝ => value (a * z + b)
  have hφ : ContDiff ℝ ∞ φ := contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hφ' : Differentiable ℝ (deriv φ) :=
    (hφ.of_le (by norm_num) : ContDiff ℝ 2 φ).differentiable_deriv_two
  have hρnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y := by
    have hn := (contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp
      (hρ.of_le (by simp) : ContMDiffAt I 𝓘(ℝ, ℝ) 1 ρ x)
    exact hn.mono (fun _ hy => hy.mdifferentiableAt (by simp))
  refine ⟨hφ.contMDiff.contMDiffAt.comp x hρ, ?_, ?_⟩
  · rw [gradientFun_comp g (hφ.differentiable (by simp) (ρ x))
      (hρ.mdifferentiableAt (by simp)), g.metric_inner_smul_self, hρgrad, mul_one]
    dsimp only [φ]
    rw [affine_cutoff_deriv]
    have hh := mul_le_mul_of_nonneg_left (hsq (a * ρ x + b)) (sq_nonneg a)
    nlinarith
  · have he := laplacian_comp_at (LeviCivita g) g
      (hφ.differentiable (by simp)) (hφ' (ρ x)) hρnear
      ((gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp))
    dsimp only [φ] at he
    rw [affine_cutoff_deriv, affine_cutoff_second_deriv, hρgrad, mul_one] at he
    have hd := deriv_nonpos (a * ρ x + b)
    have hdlo := (abs_le.mp (abs_deriv_le_derivBound (a * ρ x + b))).1
    have hddlo := (abs_le.mp (abs_deriv2_le_derivBound (a * ρ x + b))).1
    have h₁ := mul_le_mul_of_nonpos_left hρlap (mul_nonpos_of_nonneg_of_nonpos ha hd)
    have h₂ := mul_le_mul_of_nonneg_right hdlo (mul_nonneg ha hL)
    have h₃ := mul_le_mul_of_nonneg_left hddlo (sq_nonneg a)
    rw [he]
    nlinarith

end RicciFlow.Analysis.Elliptic
