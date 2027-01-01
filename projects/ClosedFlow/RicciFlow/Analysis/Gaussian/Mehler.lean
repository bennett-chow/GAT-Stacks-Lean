/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.AffineInvariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The explicit variance-one Mehler operator -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual Gaussian integral, with variance-one noise and the exact
Ornstein--Uhlenbeck coefficients. Its evolution laws use nonnegative time. -/
def mehler (h : E → F) (t : ℝ) (x : E) : F :=
  ∫ y, h (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂stdGaussian E

private theorem coefficients_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ^ 2 + Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 = 1 := by
  have he : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sq_sqrt (sub_nonneg.mpr he)]
  have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hsq]
  ring

omit [BorelSpace E] in
/-- At zero time the exact integral is the original function. -/
theorem mehler_zero [CompleteSpace F] (h : E → F) (x : E) : mehler h 0 x = h x := by
  simp [mehler]

omit [BorelSpace E] in
/-- Constants are fixed by the same integral. -/
theorem mehler_const [CompleteSpace F] (c : F) (t : ℝ) (x : E) :
    mehler (fun _ : E => c) t x = c := by
  simp [mehler]

omit [NormedSpace ℝ F] in
private theorem integrable_joint {h : E → F} (hh : Integrable h (stdGaussian E))
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : E × E =>
      h (Real.exp (-t) • z.1 + Real.sqrt (1 - Real.exp (-2 * t)) • z.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hmap := stdGaussian_map_mix (E := E) (coefficients_sq ht)
  rw [← hmap] at hh
  exact hh.comp_measurable (by fun_prop)

/-- Gaussian integrability is preserved for every nonnegative time. -/
theorem integrable_mehler {h : E → F} (hh : Integrable h (stdGaussian E))
    {t : ℝ} (ht : 0 ≤ t) : Integrable (mehler h t) (stdGaussian E) :=
  (integrable_joint hh ht).integral_prod_left

/-- Mass preservation follows from the actual Gaussian affine pushforward and
Fubini. No abstract semigroup or invariance hypothesis is assumed. -/
theorem integral_mehler {h : E → F} (hh : Integrable h (stdGaussian E))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, mehler h t x ∂stdGaussian E = ∫ x, h x ∂stdGaussian E := by
  let f : E × E → E := fun z =>
    Real.exp (-t) • z.1 + Real.sqrt (1 - Real.exp (-2 * t)) • z.2
  have hmap : ((stdGaussian E).prod (stdGaussian E)).map f = stdGaussian E :=
    stdGaussian_map_mix (E := E) (coefficients_sq ht)
  have hm : AEStronglyMeasurable h (((stdGaussian E).prod (stdGaussian E)).map f) := by
    rw [hmap]
    exact hh.aestronglyMeasurable
  calc
    _ = ∫ z, h (f z) ∂((stdGaussian E).prod (stdGaussian E)) :=
      (integral_prod _ (integrable_joint hh ht)).symm
    _ = ∫ x, h x ∂(((stdGaussian E).prod (stdGaussian E)).map f) :=
      (integral_map (by fun_prop) hm).symm
    _ = _ := by rw [hmap]

omit [BorelSpace E] in
/-- A pointwise norm bound is preserved, including at zero time. -/
theorem norm_mehler_le {h : E → F} {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (t : ℝ) (x : E) :
    ‖mehler h t x‖ ≤ B := by
  simpa [mehler] using
    norm_integral_le_of_norm_le_const (μ := stdGaussian E)
      (Filter.Eventually.of_forall (fun y => hB
        (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)))

omit [NormedSpace ℝ F] in
/-- A continuous bounded input has an integrable Mehler integrand at every
spatial point; this is pointwise, stronger than the Fubini a.e. conclusion. -/
theorem integrable_mehler_integrand {h : E → F} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (t : ℝ) (x : E) :
    Integrable (fun y => h (Real.exp (-t) • x +
      Real.sqrt (1 - Real.exp (-2 * t)) • y)) (stdGaussian E) := by
  apply (integrable_const B).mono'
  · exact (hh.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => hB _

/-- Bounded continuous inputs give jointly continuous time-space averages.
The formula is continuous even at the initial time where the noise vanishes. -/
theorem continuous_uncurry_mehler {h : E → F} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    Continuous (fun z : ℝ × E => mehler h z.1 z.2) := by
  apply continuous_of_dominated (bound := fun _ : E => B)
  · intro z
    exact (hh.comp (by fun_prop)).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => hB _
  · exact integrable_const B
  · exact Eventually.of_forall fun _ => hh.comp (by fun_prop)

/-- Every spatial slice of the jointly continuous Mehler function is continuous. -/
theorem continuous_mehler {h : E → F} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (t : ℝ) : Continuous (mehler h t) :=
  (continuous_uncurry_mehler hh hB).comp (continuous_const.prodMk continuous_id)

/-- The same explicit averaging preserves any closed real interval. -/
theorem mehler_mem_Icc {h : E → ℝ} (hh : Continuous h) {a b : ℝ}
    (hb : ∀ x, h x ∈ Set.Icc a b) (t : ℝ) (x : E) :
    mehler h t x ∈ Set.Icc a b := by
  have hB : ∀ x, ‖h x‖ ≤ max |a| |b| :=
    fun x => abs_le_max_abs_abs (hb x).1 (hb x).2
  have hint := integrable_mehler_integrand hh hB t x
  constructor
  · have hm := integral_mono (μ := stdGaussian E) (integrable_const a) hint
      (fun y => (hb _).1)
    simpa [mehler] using hm
  · have hm := integral_mono (μ := stdGaussian E) hint (integrable_const b)
      (fun y => (hb _).2)
    simpa [mehler] using hm

/-- Pointwise convergence to the actual Gaussian mean at infinite time. -/
theorem tendsto_mehler_atTop {h : E → F} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (x : E) :
    Tendsto (fun t => mehler h t x) atTop (𝓝 (∫ y, h y ∂stdGaussian E)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : E => B)
  · exact Eventually.of_forall fun _ => (hh.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hB _
  · exact integrable_const B
  · apply Eventually.of_forall
    intro y
    have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have he2 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
      have hsq : (fun t : ℝ => Real.exp (-2 * t)) = fun t => Real.exp (-t) ^ 2 := by
        funext t
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hsq]
      simpa using he.pow 2
    have hb : Tendsto (fun t : ℝ => Real.sqrt (1 - Real.exp (-2 * t))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub he2)
    have harg := (he.smul_const x).add (hb.smul_const y)
    exact hh.continuousAt.tendsto.comp (by simpa using harg)

end RicciFlow.Analysis.Gaussian
