/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.AveragedDistance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# L1 cutoff errors and capacity energy

Dominated convergence controls the zeroth-order cutoff term. A finite-energy
Cauchy--Schwarz estimate controls the derivative term. Integrability is proved
before real integrals are used as norms; convergence of differences then gives
convergence of the absolute-integral budgets.
-/

noncomputable section
open Filter
open scoped Topology
namespace MeasureTheory

/-- Dominated convergence removes the cutoff multiplier from an integrable function. -/
theorem tendsto_integral_cutoff_error {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r : X → ℝ} (hr : Integrable r μ)
    {χ : ℕ → X → ℝ} (hχ : ∀ n, Measurable (χ n))
    (hχ0 : ∀ n x, 0 ≤ χ n x) (hχ1 : ∀ n x, χ n x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, |χ n x - 1| * |r x| ∂μ) atTop (𝓝 0) := by
  have hm : ∀ n, AEStronglyMeasurable (fun x => |χ n x - 1| * |r x|) μ := by
    intro n
    have hl : AEStronglyMeasurable (fun x => |χ n x - 1|) μ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((hχ n).aestronglyMeasurable.sub
          (aestronglyMeasurable_const (b := (1 : ℝ)))).norm
    have hr' : AEStronglyMeasurable (fun x => |r x|) μ := by
      simpa only [Real.norm_eq_abs] using hr.norm.aestronglyMeasurable
    exact hl.mul hr'
  have hb : ∀ n, ∀ᵐ x ∂μ, ‖|χ n x - 1| * |r x|‖ ≤ |r x| := by
    intro n
    exact Filter.Eventually.of_forall fun x => by
      have hc : |χ n x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hχ0 n x], by linarith [hχ1 n x]⟩
      simpa only [Real.norm_eq_abs, abs_mul, abs_abs, one_mul] using
        (mul_le_mul_of_nonneg_right hc (abs_nonneg (r x)))
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => |χ n x - 1| * |r x|) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const |r x|
  simpa using tendsto_integral_of_dominated_convergence (fun x => |r x|) hm hr.norm hb hl

/-- A pointwise energy bound gives genuine integrability and an L1 estimate. -/
theorem integral_abs_le_sqrt_energy_of_sq_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f e : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (he : Integrable e μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, f x ^ 2 ≤ C ^ 2 * e x) :
    Integrable f μ ∧ (∫ x, |f x| ∂μ) ≤ C * Real.sqrt (∫ x, e x ∂μ) := by
  have hs : Integrable (fun x => f x ^ 2) μ := by
    apply (he.const_mul (C ^ 2)).mono' (hf.pow 2)
    filter_upwards [hbound] with x hx
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))] using hx
  have h2 := (memLp_two_iff_integrable_sq hf).mpr hs
  have hab : MemLp (fun x => |f x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using h2.norm
  have hh := integral_div_mass_le_sqrt_of_sq_le hab he (by simp)
    (hbound.mono fun x hx => by simpa only [sq_abs] using hx)
  have hh' : (∫ x, |f x| ∂μ) ≤ Real.sqrt (C ^ 2 * ∫ x, e x ∂μ) := by
    simpa using hh
  refine ⟨h2.integrable (by norm_num), ?_⟩
  simpa only [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] using hh'
end MeasureTheory

noncomputable section
open Filter
open scoped Topology
namespace MeasureTheory

/-- Multiplication by a cutoff minus one preserves integrability. -/
theorem integrable_cutoff_error {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r χ : X → ℝ} (hr : Integrable r μ)
    (hχ : Measurable χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) :
    Integrable (fun x => (χ x - 1) * r x) μ := by
  apply hr.bdd_mul (hχ.sub measurable_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change |χ x - 1| ≤ (1 : ℝ)
    exact abs_le.mpr ⟨by linarith [hχ0 x], by linarith [hχ1 x]⟩

/-- Two controlled cutoff errors converge to zero in L1. -/
theorem tendsto_integral_abs_affine_cutoff_error {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r ρ : X → ℝ} (hr : Integrable r μ)
    (hρ : AEStronglyMeasurable ρ μ) {W : ℝ}
    (hρW : ∀ᵐ x ∂μ, |ρ x| ≤ W)
    {χ d : ℕ → X → ℝ} (hχ : ∀ n, Measurable (χ n))
    (hχ0 : ∀ n x, 0 ≤ χ n x) (hχ1 : ∀ n x, χ n x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hd : ∀ n, Integrable (d n) μ)
    (hdlim : Tendsto (fun n => ∫ x, |d n x| ∂μ) atTop (𝓝 0)) :
    (∀ n, Integrable (fun x => (χ n x - 1) * r x + ρ x * d n x) μ) ∧
    Tendsto (fun n => ∫ x, |(χ n x - 1) * r x + ρ x * d n x| ∂μ)
      atTop (𝓝 0) := by
  have hfirst := fun n => integrable_cutoff_error hr (hχ n) (hχ0 n) (hχ1 n)
  have hsecond : ∀ n, Integrable (fun x => ρ x * d n x) μ := fun n =>
    (hd n).bdd_mul hρ (by simpa only [Real.norm_eq_abs] using hρW)
  have hint := fun n => (hfirst n).add (hsecond n)
  refine ⟨hint, ?_⟩
  have hupper : ∀ n,
      (∫ x, |(χ n x - 1) * r x + ρ x * d n x| ∂μ) ≤
        (∫ x, |χ n x - 1| * |r x| ∂μ) + W * (∫ x, |d n x| ∂μ) := by
    intro n
    have hfn : Integrable (fun x => |χ n x - 1| * |r x|) μ := by
      simpa only [Real.norm_eq_abs, abs_mul] using (hfirst n).norm
    have hdn : Integrable (fun x => W * |d n x|) μ := by
      simpa only [Real.norm_eq_abs] using (hd n).norm.const_mul W
    calc
      _ ≤ ∫ x, |χ n x - 1| * |r x| + W * |d n x| ∂μ := by
        apply integral_mono_ae (hint n).norm (hfn.add hdn)
        filter_upwards [hρW] with x hx
        change |(χ n x - 1) * r x + ρ x * d n x| ≤ _
        calc
          _ ≤ |(χ n x - 1) * r x| + |ρ x * d n x| := abs_add_le _ _
          _ ≤ _ := by
            simp only [abs_mul]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (abs_nonneg (d n x)))
      _ = _ := by rw [integral_add hfn hdn, integral_const_mul]
  have hl := (tendsto_integral_cutoff_error hr hχ hχ0 hχ1 hlim).add
    (hdlim.const_mul W)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hl)
  · intro n
    exact integral_nonneg (fun x => abs_nonneg _)
  · exact hupper
end MeasureTheory

noncomputable section
open Filter
open scoped Topology
namespace MeasureTheory
/-- L1 convergence of differences preserves the absolute-integral budget. -/
theorem tendsto_integral_abs_of_integral_abs_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} {r : X → ℝ}
    (hr : Integrable r μ) (hd : ∀ n, Integrable (fun x => f n x - r x) μ)
    (hlim : Tendsto (fun n => ∫ x, |f n x - r x| ∂μ) atTop (𝓝 0)) :
    (∀ n, Integrable (f n) μ) ∧
      Tendsto (fun n => ∫ x, |f n x| ∂μ) atTop (𝓝 (∫ x, |r x| ∂μ)) := by
  have hf : ∀ n, Integrable (f n) μ := by
    intro n
    have ha : Integrable (fun x => (f n x - r x) + r x) μ := (hd n).add hr
    simpa only [sub_add_cancel] using ha
  refine ⟨hf, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n
    exact norm_nonneg _
  · intro n
    have hfn : Integrable (fun x => |f n x|) μ := by
      simpa only [Real.norm_eq_abs] using (hf n).norm
    have hrn : Integrable (fun x => |r x|) μ := by
      simpa only [Real.norm_eq_abs] using hr.norm
    change ‖(∫ x, |f n x| ∂μ) - (∫ x, |r x| ∂μ)‖ ≤
      ∫ x, |f n x - r x| ∂μ
    rw [← integral_sub hfn hrn]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hfn.sub hrn).norm (hd n).norm
    exact Filter.Eventually.of_forall fun x => abs_abs_sub_abs_le_abs_sub _ _
end MeasureTheory

