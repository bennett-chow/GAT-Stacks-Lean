/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # The scalar-mean estimate in the three-splitting argument

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Prop_eps_reg_codim_2`, the proof of `Cl_eps_static`.
Uniform smallness on the smooth region and a global L² bound control the
contribution of its complement. The probability spaces may vary with the index.
The geometric production of these regions and bounds is a separate step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.VolumeDichotomy

/-- The exceptional set contributes at most its square-root probability times
the global L² bound. This uses the original probability without normalization. -/
theorem integral_abs_le_of_good_set_and_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) {U : Set X} (hU : MeasurableSet U)
    {δ C : ℝ} (hδ : 0 ≤ δ)
    (hgood : ∀ x ∈ U, |f x| ≤ δ)
    (henergy : (∫ x, f x ^ 2 ∂μ) ≤ C) :
    (∫ x, |f x| ∂μ) ≤ δ + Real.sqrt C * Real.sqrt (μ.real Uᶜ) := by
  have hi : Integrable f μ := hf.integrable (by norm_num)
  have hnorm : Integrable (fun x => |f x|) μ := by simpa only [Real.norm_eq_abs] using hi.norm
  have hgoodIntegral : (∫ x in U, |f x| ∂μ) ≤ δ := by
    calc
      _ ≤ ∫ _ in U, δ ∂μ :=
        setIntegral_mono_on hnorm.integrableOn (integrable_const δ).integrableOn hU hgood
      _ = μ.real U * δ := by
        simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      _ ≤ δ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ) (s := U)) hδ
  have hnormLp : MemLp (fun x => |f x|) 2 (μ.restrict Uᶜ) := by
    simpa only [Real.norm_eq_abs] using (hf.restrict Uᶜ).norm
  have hone : MemLp (fun _ : X => (1 : ℝ)) 2 (μ.restrict Uᶜ) := memLp_const 1
  have hbad := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => abs_nonneg (f x))
    (Eventually.of_forall fun _ : X => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hnormLp)
    (by simpa only [ENNReal.ofReal_ofNat] using hone)
  have hbadIntegral : (∫ x in Uᶜ, |f x| ∂μ) ≤
      Real.sqrt C * Real.sqrt (μ.real Uᶜ) := by
    have hsquare : (∫ x in Uᶜ, f x ^ 2 ∂μ) ≤ C :=
      (setIntegral_le_integral hf.integrable_sq
        (Eventually.of_forall fun x => sq_nonneg (f x))).trans henergy
    have hbad' : (∫ x in Uᶜ, |f x| ∂μ) ≤
        Real.sqrt (∫ x in Uᶜ, f x ^ 2 ∂μ) * Real.sqrt (μ.real Uᶜ) := by
      simpa only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const,
        measureReal_restrict_apply_univ, smul_eq_mul, mul_one, Real.sqrt_eq_rpow,
        one_div] using hbad
    exact hbad'.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsquare)
      (Real.sqrt_nonneg _))
  rw [← integral_add_compl hU hnorm]
  exact add_le_add hgoodIntegral hbadIntegral

/-- Local uniform convergence to zero on sets of asymptotically full probability
and a uniform L² bound imply convergence of the scalar means, even on varying
spaces. This is the measure estimate used in the staticity claim of §16. -/
theorem tendsto_integral_of_good_sets_and_uniform_L2
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → ℝ) (hf : ∀ i, MemLp (f i) 2 (μ i))
    (U : ∀ i, Set (X i)) (hU : ∀ i, MeasurableSet (U i))
    {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδlim : Tendsto δ atTop (𝓝 0))
    {C : ℝ}
    (hgood : ∀ i, ∀ x ∈ U i, |f i x| ≤ δ i)
    (henergy : ∀ i, (∫ x, f i x ^ 2 ∂μ i) ≤ C)
    (hbad : Tendsto (fun i => (μ i).real (U i)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 0) := by
  have hbound : ∀ i, ‖∫ x, f i x ∂μ i‖ ≤
      δ i + Real.sqrt C * Real.sqrt ((μ i).real (U i)ᶜ) := by
    intro i
    apply (norm_integral_le_integral_norm _).trans
    simpa only [Real.norm_eq_abs] using
      integral_abs_le_of_good_set_and_L2 (μ i) (hf i) (hU i) (hδ i)
        (hgood i) (henergy i)
  have hlim : Tendsto (fun i => δ i + Real.sqrt C * Real.sqrt ((μ i).real (U i)ᶜ))
      atTop (𝓝 0) := by
    simpa using hδlim.add (tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto 0 |>.comp hbad))
  exact squeeze_zero_norm hbound hlim

end RicciFlow.VolumeDichotomy
