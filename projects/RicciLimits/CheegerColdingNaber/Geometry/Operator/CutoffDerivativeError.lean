/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Operator.GradientGluingEnergy
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! Pointwise derivative errors of an actual cutoff product. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual cutoff gradient differs from the original gradient by an error
controlled by the original energy and scalar square. Smoothness is local. -/
theorem inner_gradFun_cutoff_mul_sub_le (g : SmoothRiemannianMetric I M)
    {f χ : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hχ : MDifferentiableAt I 𝓘(ℝ, ℝ) χ x)
    (hχx : χ x ∈ Icc 0 1) {C : ℝ} (hχC : normGradSqFun g χ x ≤ C) :
    g.inner x (gradFun g (fun y => χ y * f y) x - gradFun g f x)
      (gradFun g (fun y => χ y * f y) x - gradFun g f x) ≤
        2 * normGradSqFun g f x + 2 * C * (f x) ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have henergy (v : TangentSpace I x) : g.inner x v v = ‖v‖ ^ 2 :=
    real_inner_self_eq_norm_sq v
  have hgrad : gradFun g (fun y => χ y * f y) x - gradFun g f x =
      (χ x - 1) • gradFun g f x + f x • gradFun g χ x := by
    have hh := gradientFun_mul g hχ hf
    simp only [gradient_eq_gradFun] at hh
    rw [hh]
    module
  have hχsq : (χ x - 1) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (χ x), mul_nonneg (hχx.1) (sub_nonneg.mpr hχx.2)]
  have htriangle := norm_add_le ((χ x - 1) • gradFun g f x) (f x • gradFun g χ x)
  have hsquare := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    htriangle
  have hsum : (‖(χ x - 1) • gradFun g f x‖ + ‖f x • gradFun g χ x‖) ^ 2 ≤
      2 * (‖(χ x - 1) • gradFun g f x‖ ^ 2 + ‖f x • gradFun g χ x‖ ^ 2) := add_sq_le
  have hfirst := mul_le_mul_of_nonneg_right hχsq (normGradSqFun_nonneg g f x)
  have hsecond := mul_le_mul_of_nonneg_left hχC (sq_nonneg (f x))
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsquare hsum
  simp only [normGradSqFun_def, henergy] at hfirst hsecond ⊢
  rw [hgrad]
  nlinarith only [hsquare, hsum, hfirst, hsecond]

/-- Uniform bounds on a cutoff's gradient energy and absolute Laplacian control
its actual squared Laplacian error. No global regularity of the other factor
is imposed. The constants need not be sharp for collar convergence. -/
theorem laplacian_cutoff_mul_sub_sq_le (g : SmoothRiemannianMetric I M)
    {f χ : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hχ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ U)
    (hχx : χ x ∈ Icc 0 1) {C : ℝ}
    (hχC : normGradSqFun g χ x ≤ C)
    (hχLap : |laplacian (LeviCivita g) g χ x| ≤ C) :
    (laplacian (LeviCivita g) g (fun y => χ y * f y) x -
      laplacian (LeviCivita g) g f x) ^ 2 ≤
        4 * (laplacian (LeviCivita g) g f x) ^ 2 +
        4 * C ^ 2 * (f x) ^ 2 + 8 * C * normGradSqFun g f x := by
  have hfnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hχnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) χ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hχ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hprod := laplacian_mul_at (LeviCivita g) g hχnear hfnear
    ((gradientFun_contMDiffAt g (hχ.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g (hf.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp))
  simp only [gradient_eq_gradFun] at hprod
  have hC : 0 ≤ C := (abs_nonneg _).trans hχLap
  have hχsq : (χ x - 1) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (χ x), mul_nonneg (hχx.1) (sub_nonneg.mpr hχx.2)]
  have hfirst := mul_le_mul_of_nonneg_right hχsq
    (sq_nonneg (laplacian (LeviCivita g) g f x))
  have hlsq : (laplacian (LeviCivita g) g χ x) ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr hχLap
  have hsecond := mul_le_mul_of_nonneg_left hlsq (sq_nonneg (f x))
  have hcross := (SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
    (gradFun g χ x) (gradFun g f x)).trans
      (mul_le_mul_of_nonneg_right hχC (normGradSqFun_nonneg g f x))
  let A := (χ x - 1) * laplacian (LeviCivita g) g f x
  let B := f x * laplacian (LeviCivita g) g χ x
  let D := g.inner x (gradFun g χ x) (gradFun g f x)
  have hsum₁ : (A + B + 2 * D) ^ 2 ≤ 2 * ((A + B) ^ 2 + (2 * D) ^ 2) := add_sq_le
  have hsum₂ : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := add_sq_le
  have herror : laplacian (LeviCivita g) g (fun y => χ y * f y) x -
      laplacian (LeviCivita g) g f x = A + B + 2 * D := by
    rw [hprod]
    dsimp only [A, B, D]
    ring
  rw [herror]
  dsimp only [A, B, D] at hsum₁ hsum₂ ⊢
  rw [normGradSqFun_def]
  nlinarith only [hsum₁, hsum₂, hfirst, hsecond, hcross]
end DifferentialGeometry
