/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ExponentialMoments
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-!
# Exponentially weighted gradient and Hessian estimates

The tested weighted Green identity gives the exact integration step in
Bamler III `eq_nabf4_nab2f2`, using the actual density and intrinsic Hessian.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted Green identity with an arbitrary signed smooth test.
No probability normalization or Ricci-flow equation is required. -/
theorem integral_density_exp_test_laplacian_potential
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) (α : ℝ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    let f := perelmanPotential n τ u
    (∫ x, u x * Real.exp (α * f x) * ψ x * laplacian (LeviCivita g) g f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    (1 - α) * (∫ x, u x * Real.exp (α * f x) * ψ x * normGradSqFun g f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) -
    ∫ x, u x * Real.exp (α * f x) *
      g.inner x (gradientFun g ψ x) (gradientFun g f x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential n τ u
  let w := fun x => u x * Real.exp (α * f x)
  let q := normGradSqFun g f
  let B := fun x => g.inner x (gradientFun g ψ x) (gradientFun g f x)
  have hf := perelmanPotential_contMDiff n hτ hu hpos
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := hu.mul
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hf))
  have hq : ContMDiff I 𝓘(ℝ) ∞ q := normGradSqFun_contMDiff g hf
  have hB : Continuous B := by
    exact (contMDiff_g_inner_of_smooth_sections g
      (gradG g ⟨ψ, hψ⟩) (gradG g ⟨f, hf⟩)).continuous
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    g (hw.mul hψ) hf (HasCompactSupport.of_compactSpace _)
  have he (x : M) : g.inner x (gradientFun g (fun y => w y * ψ y) x) (gradientFun g f x) =
      w x * B x + (α - 1) * (w x * ψ x * q x) := by
    rw [gradientFun_mul g (hw.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp)),
      gradient_density_exp_potential g n hτ hu hpos α x]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    change w x * B x + ψ x * (((α - 1) * w x) * q x) = _
    ring
  change (∫ x, g.inner x (gradientFun g (fun y => w y * ψ y) x) (gradientFun g f x) ∂μ) =
    -(∫ x, w x * ψ x * ΔG g ⟨_, hf⟩ x ∂μ) at hgreen
  simp_rw [he] at hgreen
  erw [integral_add (hi (hw.continuous.mul hB))
      ((hi ((hw.continuous.mul hψ.continuous).mul hq.continuous)).const_mul (α - 1)),
    integral_const_mul] at hgreen
  dsimp only [f, w, q, B, μ] at hgreen ⊢
  simp_rw [laplacian_levi_eq g hf]
  simp only [Pi.mul_apply] at hgreen
  linarith only [hgreen]

/-- The source weighted fourth-power gradient estimate with the explicit
purely dimensional constant `4*(n+4)`, valid for every `α≤1/4`. -/
theorem integral_density_exp_gradient_four_le_hessian
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ α : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 4) :
    let f := perelmanPotential n τ u
    (∫ x, u x * Real.exp (α * f x) * (normGradSqFun g f x) ^ 2
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
    (4 * ((Module.finrank ℝ E : ℝ) + 4)) *
      ∫ x, u x * Real.exp (α * f x) * normSq0S g x 2 (hessTensorAt g f x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential n τ u
  let w := fun x => u x * Real.exp (α * f x)
  let q := normGradSqFun g f
  let L := laplacian (LeviCivita g) g f
  let Hsq := fun x => normSq0S g x 2 (hessTensorAt g f x)
  let B := fun x => g.inner x (gradientFun g q x) (gradientFun g f x)
  let d : ℝ := Module.finrank ℝ E
  have hf := perelmanPotential_contMDiff n hτ hu hpos
  have hq : ContMDiff I 𝓘(ℝ) ∞ q := normGradSqFun_contMDiff g hf
  have hw : Continuous w := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hL : Continuous L := (contMDiff_laplacian_leviCivita g hf).continuous
  have hH : Continuous Hsq := (normSq_hessTensorAt_contMDiff g hf).continuous
  have hB : Continuous B :=
    (contMDiff_g_inner_of_smooth_sections g (gradG g ⟨q, hq⟩) (gradG g ⟨f, hf⟩)).continuous
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwpos (x : M) : 0 ≤ w x := (mul_pos (hpos x) (Real.exp_pos _)).le
  have hpoint (x : M) : B x + q x * L x ≤ (1 / 2 : ℝ) * (q x) ^ 2 + (d + 4) * Hsq x := by
    have hn : 0 ≤ Hsq x := normSq0S_nonneg g x 2 _
    have hs := Real.sq_sqrt hn
    have ha := abs_hess_gradient_le_sqrt_normSq_mul_normGradSq g f x
    have ha' := le_abs_self (hessFun g f x (gradientFun g f x) (gradientFun g f x))
    have hcross : B x ≤ (q x) ^ 2 / 4 + 4 * Hsq x := by
      dsimp only [B]
      rw [inner_gradient_normGradSq_eq_two_hess g hf x]
      nlinarith only [ha, ha', hs, sq_nonneg (q x / 2 - 2 * Real.sqrt (Hsq x))]
    have htrace : (L x) ^ 2 ≤ d * Hsq x :=
      laplacian_sq_le_dim_mul_normSq_hessTensorAt g hf x
    nlinarith only [hcross, htrace, sq_nonneg (q x / 2 - L x)]
  have hgreen := integral_density_exp_test_laplacian_potential g n hτ hu hpos α hq
  change (∫ x, w x * q x * L x ∂μ) =
    (1 - α) * (∫ x, w x * q x * q x ∂μ) - ∫ x, w x * B x ∂μ at hgreen
  have hqq (x : M) : w x * q x * q x = w x * (q x) ^ 2 := by ring
  simp_rw [hqq] at hgreen
  have hb := integral_mono (hi (hw.mul (hB.add (hq.continuous.mul hL))))
    (hi (hw.mul ((continuous_const.mul (hq.continuous.pow 2)).add
      (continuous_const.mul hH))))
    (fun x => mul_le_mul_of_nonneg_left (hpoint x) (hwpos x))
  have hlhs : (∫ x, w x * (B x + q x * L x) ∂μ) =
      (∫ x, w x * B x ∂μ) + ∫ x, w x * q x * L x ∂μ := by
    erw [← integral_add (hi (hw.mul hB)) (hi ((hw.mul hq.continuous).mul hL))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply]
    ring
  have hrhs : (∫ x, w x * ((1 / 2 : ℝ) * (q x) ^ 2 + (d + 4) * Hsq x) ∂μ) =
      (1 / 2 : ℝ) * (∫ x, w x * (q x) ^ 2 ∂μ) +
        (d + 4) * ∫ x, w x * Hsq x ∂μ := by
    erw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi (hw.mul (hq.continuous.pow 2))).const_mul (1 / 2 : ℝ))
        ((hi (hw.mul hH)).const_mul (d + 4))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  change (∫ x, w x * (B x + q x * L x) ∂μ) ≤
    ∫ x, w x * ((1 / 2 : ℝ) * (q x) ^ 2 + (d + 4) * Hsq x) ∂μ at hb
  rw [hlhs, hrhs] at hb
  have hQ : 0 ≤ ∫ x, w x * (q x) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (hwpos x) (sq_nonneg _)
  have hsmall := mul_nonneg (sub_nonneg.mpr hα) hQ
  change (∫ x, w x * (q x) ^ 2 ∂μ) ≤ (4 * (d + 4)) * ∫ x, w x * Hsq x ∂μ
  nlinarith only [hb, hgreen, hsmall]

end DifferentialGeometry.PDE.RicciFlow.Entropy
