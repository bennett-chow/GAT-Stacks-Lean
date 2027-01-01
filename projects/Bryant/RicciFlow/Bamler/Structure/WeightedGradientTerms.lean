/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedGradient
import RicciFlow.Bamler.Structure.WeightedInnerSlab

/-! # The gradient and exponential terms in the improved weighted estimate -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the inner slab, the remaining gradient/exponential terms are
controlled by the weighted Hessian square and reciprocal time. This slice
bound needs no entropy lower bound or connectedness assumption. -/
theorem integral_exp_kernelPotential_gradient_terms_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r α : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8)) :
    let f := kernelPotential S.base.metric K t T p
    let q := normGradSqFun (S.base.metric t) f
    (∫ x, (q x + (T - t) * (q x) ^ 2 + (1 / (T - t)) * Real.exp (α * f x) +
      1 / (T - t)) * Real.exp (2 * α * f x)
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      8 * ((Module.finrank ℝ E : ℝ) + 4) * (T - t) *
        (∫ x, Real.exp (2 * α * f x) *
          normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x)
          ∂conjugateKernelMeasure S.base.metric K T p t) +
      3 * Real.exp (11 * (Module.finrank ℝ E : ℝ)) / (T - t) := by
  let n : ℝ := Module.finrank ℝ E
  let τ := T - t
  let f := kernelPotential S.base.metric K t T p
  let q := normGradSqFun (S.base.metric t) f
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let e := fun (c : ℝ) x => Real.exp (c * f x)
  have hτ : 0 < τ := sub_pos.mpr ht.2
  have hat : a < t := by have hr2 := sq_pos_of_pos hr; linarith only [ha, ht.1, hr2]
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat.le ht.2.le hTb p
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := kernelPotential_contMDiff hK hat.le ht.2 hTb p
  have hq : Continuous q := (normGradSqFun_contMDiff (S.base.metric t) hf).continuous
  have he (c : ℝ) : Continuous (e c) :=
    Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hi {φ : M → ℝ} (hc : Continuous φ) : Integrable φ ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq2 : Integrable (fun x => e (2 * α) x * (q x) ^ 2) ν := hi ((he _).mul (hq.pow 2))
  have hi2 := hi (he (2 * α))
  have hi3 := hi (he (3 * α))
  have hlhs : Integrable (fun x =>
      (q x + τ * (q x) ^ 2 + (1 / τ) * e α x + 1 / τ) * e (2 * α) x) ν :=
    hi ((((hq.add (continuous_const.mul (hq.pow 2))).add
      (continuous_const.mul (he α))).add continuous_const).mul (he (2 * α)))
  have hrhs := ((hq2.const_mul (2 * τ)).add (hi3.const_mul (1 / τ))).add
    (hi2.const_mul (2 / τ))
  have hpoint (x : M) :
      (q x + τ * (q x) ^ 2 + (1 / τ) * e α x + 1 / τ) * e (2 * α) x ≤
      2 * τ * (e (2 * α) x * (q x) ^ 2) + (1 / τ) * e (3 * α) x +
        (2 / τ) * e (2 * α) x := by
    have hy : q x ≤ τ * (q x) ^ 2 + 1 / τ := by
      apply (mul_le_mul_iff_right₀ hτ).mp
      field_simp [hτ.ne']
      nlinarith only [sq_nonneg (τ * q x - 1 / 2)]
    have hm := mul_le_mul_of_nonneg_right hy (Real.exp_pos (2 * α * f x)).le
    have heq : e α x * e (2 * α) x = e (3 * α) x := by
      dsimp only [e]
      rw [← Real.exp_add]
      congr 1
      ring
    change q x * e (2 * α) x ≤ (τ * (q x) ^ 2 + 1 / τ) * e (2 * α) x at hm
    rw [← heq]
    simp only [div_eq_mul_inv] at hm ⊢
    nlinarith only [hm]
  have hint := integral_mono hlhs hrhs hpoint
  simp only [Pi.add_apply] at hint
  erw [integral_add ((hq2.const_mul (2 * τ)).add (hi3.const_mul (1 / τ)))
      (hi2.const_mul (2 / τ)), integral_add (hq2.const_mul (2 * τ)) (hi3.const_mul (1 / τ)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hgrad := integral_exp_kernelPotential_gradient_four_le_hessian hK hat.le ht.2 hTb p
    (show 2 * α ≤ 1 / 4 by linarith only [hα.2])
  have hgrad' := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ 2 * τ by positivity)
  have hmass (c : ℝ) (hc : c ∈ Icc (0 : ℝ) (1 / 2)) :
      (∫ x, e c x ∂ν) ≤ Real.exp (11 * n) := by
    have hh := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
      ha hr hTb ht p hc
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right
      (show 0 ≤ 11 * n by dsimp only [n]; positivity) (hc.2.trans (by norm_num))))
  have h2 := mul_le_mul_of_nonneg_left
    (hmass (2 * α) ⟨by linarith only [hα.1], by linarith only [hα.2]⟩)
    (show 0 ≤ 2 / τ by positivity)
  have h3 := mul_le_mul_of_nonneg_left
    (hmass (3 * α) ⟨by linarith only [hα.1], by linarith only [hα.2]⟩)
    (show 0 ≤ 1 / τ by positivity)
  change (∫ x, (q x + τ * (q x) ^ 2 + (1 / τ) * e α x + 1 / τ) * e (2 * α) x ∂ν) ≤
    8 * (n + 4) * τ * (∫ x, e (2 * α) x *
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) ∂ν) +
      3 * Real.exp (11 * n) / τ
  simp only [div_eq_mul_inv] at hint h2 h3 ⊢
  nlinarith only [hint, hgrad', h2, h3]

end RicciFlow.Bamler.Structure
