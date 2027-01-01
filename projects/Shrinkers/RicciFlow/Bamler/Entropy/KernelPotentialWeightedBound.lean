/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialWeightedProduct
import RicciFlow.Geometry.Operator.Hessian.GradientNorm
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Norm bound for the actual potential-weighted heat residual

The exact canonical-potential product identity is bounded by the actual
intrinsic Hessian trace and metric Cauchy–Schwarz. Only the observable's
value at the selected point must be nonnegative; every real weight parameter
is allowed. This is the general-observable ingredient of the first upper
bound leading to `eq_ealphf_square_nab2_nab_p` in Bamler III,
arXiv:2009.03243v2, `Prop_properties_splitting_map`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- One-use scalar bound after dropping the nonpositive quadratic weight term. -/
private theorem potential_product_bound (α w L Q R z C A B : ℝ)
    (hw : 0 ≤ w) (hQ : 0 ≤ Q) (hz : 0 ≤ z) (hL : |L| ≤ A) (hC : |C| ≤ B) :
    -2 * α * w * L + α * (1 - α) * w * Q - α * w * R + α * z * w - 2 * α * C ≤
      |α| * w * (2 * A + Q + |R| + z) + 2 * |α| * B := by
  have hb (v : ℝ) : -(α * v) ≤ |α| * |v| := by
    simpa only [abs_mul] using neg_le_abs (α * v)
  have hL' : -(α * L) ≤ |α| * A :=
    (hb L).trans (mul_le_mul_of_nonneg_left hL (abs_nonneg α))
  have hLw := mul_le_mul_of_nonneg_right hL' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hw)
  have hQcoef : α * (1 - α) ≤ |α| := by nlinarith [le_abs_self α, sq_nonneg α]
  have hQw := mul_le_mul_of_nonneg_right hQcoef (mul_nonneg hw hQ)
  have hRw := mul_le_mul_of_nonneg_right (hb R) hw
  have hzw := mul_le_mul_of_nonneg_right (le_abs_self α) (mul_nonneg hz hw)
  have hC' : -(α * C) ≤ |α| * B :=
    (hb C).trans (mul_le_mul_of_nonneg_left hC (abs_nonneg α))
  nlinarith only [hLw, hQw, hRw, hzw, hC']

/-- Upper bound for a nonnegative observable weighted by the actual kernel potential. -/
theorem kernelPotential_weighted_heat_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (W : ℝ → M → ℝ) (x : M)
    (hW : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry W) (t, x)) (α : ℝ) (hW0 : 0 ≤ W t x) :
    let f := fun r => kernelPotential S.base.metric K r T p
    deriv (fun r => W r x * Real.exp (α * f r x)) t -
      sliceLaplacian S.base.metric t (fun y => W t y * Real.exp (α * f t y)) x ≤
    Real.exp (α * f t x) *
      ((deriv (fun r => W r x) t - sliceLaplacian S.base.metric t (W t) x) +
        |α| * W t x *
          (2 * Real.sqrt (Module.finrank ℝ E : ℝ) *
              Real.sqrt (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x)) +
            normGradSqFun (S.base.metric t) (f t) x + |metricScalarAt (S.base.metric t) x| +
            (Module.finrank ℝ E : ℝ) / (2 * (T - t))) +
        2 * |α| * Real.sqrt (normGradSqFun (S.base.metric t) (W t) x) *
          Real.sqrt (normGradSqFun (S.base.metric t) (f t) x)) := by
  dsimp only
  rw [kernelPotential_weighted_heat_eq S hS hflow hg hK ht hTb p W x hW α]
  let g := S.base.metric t
  let f := kernelPotential S.base.metric K t T p
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := kernelPotential_contMDiff hK ht.1.le ht.2 hTb p
  have hl : |sliceLaplacian S.base.metric t f x| ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) := by
    change |laplacian (LeviCivita g) g f x| ≤ _
    have hh := Real.sqrt_le_sqrt (laplacian_sq_le_dim_mul_normSq_hessTensorAt g hf x)
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg (Module.finrank ℝ E))] using hh
  have hc : |g.inner x (gradientFun g (W t) x) (gradientFun g f x)| ≤
      Real.sqrt (normGradSqFun g (W t) x) * Real.sqrt (normGradSqFun g f x) :=
    g.abs_metric_inner_le_sqrt_metric_quadratic x _ _
  have hz : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (T - t)) :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sub_pos.mpr ht.2).le)
  have hb := potential_product_bound α (W t x) (sliceLaplacian S.base.metric t f x)
    (normGradSqFun g f x) (metricScalarAt g x) ((Module.finrank ℝ E : ℝ) / (2 * (T - t)))
    (g.inner x (gradientFun g (W t) x) (gradientFun g f x))
    (Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)))
    (Real.sqrt (normGradSqFun g (W t) x) * Real.sqrt (normGradSqFun g f x))
    hW0 (normGradSqFun_nonneg g f x) hz hl hc
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  dsimp only [g, f] at hb ⊢
  simp only [div_eq_mul_inv] at hb ⊢
  nlinarith only [hb]

end RicciFlow.Bamler.Entropy
