import IndexTheory.Donaldson.GaussianThetaBounds
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty

/-!
# Holomorphy from Gaussian convergence at every positive height

A compact subset of the upper half-plane has a strictly positive minimum
height.  The Gaussian series at that height is a common summable majorant.
This gives normal convergence and holomorphy of the actual theta sum.
-/

namespace IndexTheory.Donaldson
open Complex Filter Asymptotics
open scoped UpperHalfPlane Manifold Topology

universe u

/-- Normal convergence on the upper half-plane.  The input is ordinary
Gaussian convergence, with no derivative estimates or holomorphy assumed. -/
theorem summableLocallyUniformlyOn_gaussianTheta {ι : Type u} {weight : ι → ℝ}
    (hweight : ∀ v, 0 ≤ weight v)
    (hs : ∀ y : ℝ, 0 < y → Summable (fun v => Real.exp (-Real.pi * weight v * y))) :
    SummableLocallyUniformlyOn (fun (v : ι) (τ : ℂ) => exp (Real.pi * I * (weight v : ℂ) * τ))
      {τ : ℂ | 0 < τ.im} := by
  apply SummableLocallyUniformlyOn_of_locally_bounded
    (isOpen_lt continuous_const Complex.continuous_im)
  intro K hK hKc
  by_cases hne : K.Nonempty
  · obtain ⟨τ₀, hτ₀, hmin⟩ := hKc.exists_isMinOn hne Complex.continuous_im.continuousOn
    refine ⟨fun v => Real.exp (-Real.pi * weight v * τ₀.im), hs τ₀.im (hK hτ₀), ?_⟩
    intro v τ hτ
    rw [norm_gaussianTheta_term]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hmin hτ) (mul_nonneg Real.pi_pos.le (hweight v))
    nlinarith
  · refine ⟨fun _ => 0, summable_zero, ?_⟩
    intro v τ hτ
    exact False.elim (hne ⟨τ, hτ⟩)

/-- Holomorphy of the actual complex theta sum on its natural domain. -/
theorem differentiableOn_gaussianTheta {ι : Type u} {weight : ι → ℝ}
    (hweight : ∀ v, 0 ≤ weight v)
    (hs : ∀ y : ℝ, 0 < y → Summable (fun v => Real.exp (-Real.pi * weight v * y))) :
    DifferentiableOn ℂ (gaussianTheta weight) {τ : ℂ | 0 < τ.im} := by
  exact (summableLocallyUniformlyOn_gaussianTheta hweight hs).differentiableOn
    (isOpen_lt continuous_const Complex.continuous_im) (by intro v τ hτ; fun_prop)

/-- Pointwise holomorphy, useful for composition with the upper-half-plane
manifold inclusion. -/
theorem differentiableAt_gaussianTheta {ι : Type u} {weight : ι → ℝ}
    (hweight : ∀ v, 0 ≤ weight v)
    (hs : ∀ y : ℝ, 0 < y → Summable (fun v => Real.exp (-Real.pi * weight v * y)))
    {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ (gaussianTheta weight) τ :=
  (differentiableOn_gaussianTheta hweight hs τ hτ).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ)

/-- The manifold differentiability interface used by mathlib modular forms. -/
theorem mdifferentiable_gaussianTheta {ι : Type u} {weight : ι → ℝ}
    (hweight : ∀ v, 0 ≤ weight v)
    (hs : ∀ y : ℝ, 0 < y → Summable (fun v => Real.exp (-Real.pi * weight v * y))) :
    MDiff (fun τ : ℍ => gaussianTheta weight τ) :=
  fun τ => (differentiableAt_gaussianTheta hweight hs τ.im_pos).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe

/-- Integer exponents give period two, independently of any analytic
convergence assumption. -/
theorem gaussianTheta_two_add_of_int {ι : Type u} (weight : ι → ℤ) (τ : ℂ) :
    gaussianTheta (fun v => (weight v : ℝ)) (2 + τ) =
      gaussianTheta (fun v => (weight v : ℝ)) τ := by
  apply tsum_congr
  intro v
  have he : exp (Real.pi * I * ((weight v : ℝ) : ℂ) * 2) = 1 := by
    rw [show Real.pi * I * ((weight v : ℝ) : ℂ) * 2 =
      (weight v : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]
  rw [mul_add, exp_add, he, one_mul]

/-- A uniform positive exponent gap gives exponential decay at the infinite
cusp, from Gaussian convergence at a single reference height. -/
theorem isBigO_gaussianTheta_exp_at_im_infty {ι : Type u} {weight : ι → ℝ}
    {a y₀ : ℝ} (hweight : ∀ v, a ≤ weight v)
    (hs : Summable (fun v => Real.exp (-Real.pi * weight v * y₀))) :
    (fun τ : ℂ => gaussianTheta weight τ) =O[comap Complex.im atTop]
      (fun τ : ℂ => Real.exp (-Real.pi * a * τ.im)) := by
  simp_rw [IsBigO, IsBigOWith, Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨Real.exp (Real.pi * a * y₀) * ∑' v, Real.exp (-Real.pi * weight v * y₀),
    y₀, fun y hy τ hτ => ?_⟩
  have hh := norm_gaussianTheta_div_exp_le hweight hs (τ := τ) (hτ.symm ▸ hy)
  rw [div_le_iff₀ (Real.exp_pos _)] at hh
  simpa only [Real.norm_eq_abs, Real.abs_exp] using hh

/-- The positive-gap theta series tends uniformly to zero as the imaginary
part tends to infinity; all real parts are included by the filter. -/
theorem tendsto_gaussianTheta_zero_at_im_infty {ι : Type u} {weight : ι → ℝ}
    {a y₀ : ℝ} (ha : 0 < a) (hweight : ∀ v, a ≤ weight v)
    (hs : Summable (fun v => Real.exp (-Real.pi * weight v * y₀))) :
    Tendsto (gaussianTheta weight) (comap Complex.im atTop) (𝓝 0) := by
  apply (isBigO_gaussianTheta_exp_at_im_infty hweight hs).trans_tendsto
  have him : Tendsto Complex.im (comap Complex.im atTop) atTop := tendsto_comap
  have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (him.const_mul_atTop (mul_pos Real.pi_pos ha))
  convert hh using 1
  ext τ
  congr 1
  ring

/-- The upper-half-plane manifold form of the same limit. -/
theorem tendsto_gaussianTheta_zero_atImInfty {ι : Type u} {weight : ι → ℝ}
    {a y₀ : ℝ} (ha : 0 < a) (hweight : ∀ v, a ≤ weight v)
    (hs : Summable (fun v => Real.exp (-Real.pi * weight v * y₀))) :
    Tendsto (fun τ : ℍ => gaussianTheta weight τ) UpperHalfPlane.atImInfty (𝓝 0) :=
  (tendsto_gaussianTheta_zero_at_im_infty ha hweight hs).comp
    UpperHalfPlane.tendsto_coe_atImInfty

end IndexTheory.Donaldson
