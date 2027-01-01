/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.MixedHarmonicLaplacianBound

/-! Adjustable mixed-Laplacian bounds in terms of actual diagonal energies. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem sqrt_product_young {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    2 * (Real.sqrt a * Real.sqrt b) ≤ t⁻¹ * a + t * b := by
  have hs := sq_nonneg (Real.sqrt a - t * Real.sqrt b)
  rw [sub_sq, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at hs
  calc
    _ ≤ (a + t ^ 2 * b) / t := (le_div_iff₀ ht).mpr (by nlinarith)
    _ = _ := by field_simp

/-- Each positive parameter gives a linear energy bound for the actual mixed
Laplacian. The first Hessian and shifted Ricci energies can tend to zero while
the second pair merely stays bounded; no last-coordinate Hessian decay is assumed. -/
theorem abs_laplacian_inner_gradFun_le_weighted_energies
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hfh : ∀ y ∈ U, laplacian (LeviCivita g) g f y = 0)
    (hhh : ∀ y ∈ U, laplacian (LeviCivita g) g h y = 0)
    {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) (hRic : ricciBoundedBelowOn g U (-κ))
    {x : M} (hx : x ∈ U) :
    let Ef := normGradSqFun g f x
    let Eh := normGradSqFun g h x
    let Hf := normSq0S g x 2 (hessTensorAt g f x)
    let Hh := normSq0S g x 2 (hessTensorAt g h x)
    let Qf := ricciTensor g x (gradFun g f x) (gradFun g f x) + κ * Ef
    let Qh := ricciTensor g x (gradFun g h x) (gradFun g h x) + κ * Eh
    |laplacian (LeviCivita g) g (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x| ≤
      t⁻¹ * (Hf + Qf) + t * (Hh + Qh) + κ * (Ef + Eh) := by
  dsimp only
  have hQf : 0 ≤ ricciTensor g x (gradFun g f x) (gradFun g f x) +
      κ * normGradSqFun g f x := by
    have hr := hRic x hx (gradFun g f x)
    change -κ * normGradSqFun g f x ≤ _ at hr
    linarith
  have hQh : 0 ≤ ricciTensor g x (gradFun g h x) (gradFun g h x) +
      κ * normGradSqFun g h x := by
    have hr := hRic x hx (gradFun g h x)
    change -κ * normGradSqFun g h x ≤ _ at hr
    linarith
  have hH := sqrt_product_young (normSq0S_nonneg g x 2 (hessTensorAt g f x))
    (normSq0S_nonneg g x 2 (hessTensorAt g h x)) ht
  have hQ := sqrt_product_young hQf hQh ht
  have hE := sqrt_product_young (normGradSqFun_nonneg g f x)
    (normGradSqFun_nonneg g h x) (by norm_num : (0 : ℝ) < 1)
  simp only [inv_one, one_mul] at hE
  have hκE := mul_le_mul_of_nonneg_left hE hκ
  have hb := abs_laplacian_inner_gradFun_le_of_local_ricci_lower_bound
    g hU hf hh hfh hhh hκ hRic hx
  dsimp only at hb
  nlinarith
end DifferentialGeometry
