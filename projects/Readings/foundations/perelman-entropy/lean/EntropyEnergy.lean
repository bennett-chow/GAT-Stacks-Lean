/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gradient energy of a finite positive sum of heat exponentials

In a real inner product space write M(t) for the mass after weighting each
frequency a by exp(-t ‖a‖²), and g(t) for the weighted sum of the frequencies.
An auxiliary Hilbert space compares the integrals of ‖g‖² and ‖g‖²/M.
This file does not assume or formalize an approximation of a Ricci flow.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace RicciFlow.Bamler.EntropyEnergy

/-- Integrate between the denominator R and the denominator R+C.
Here -2q is the derivative of R². -/
-- BEGIN READER integral_window
theorem integral_window {R M q : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ t : ℝ, 0 < R t) (hq : ∀ t : ℝ, 0 ≤ q t)
    (hd : ∀ t : ℝ, HasDerivAt (fun x => R x ^ 2) (-2 * q t) t)
    (hend : Tendsto R atTop (𝓝 0))
    (hb : ∀ t ∈ Ici (0 : ℝ), R t ≤ M t ∧ M t ≤ R t + C)
    (hm : AEStronglyMeasurable (fun t => q t / M t) (volume.restrict (Ioi 0))) :
    IntegrableOn (fun t => q t / M t) (Ioi 0) ∧
    R 0 - C * Real.log ((R 0 + C) / C) ≤ (∫ t in Ioi (0 : ℝ), q t / M t) ∧
    (∫ t in Ioi (0 : ℝ), q t / M t) ≤ R 0 := by
  have dr (x : ℝ) : HasDerivAt R (-(q x / R x)) x := by
    have h := (hd x).sqrt (pow_ne_zero _ (hR x).ne')
    simp only [Real.sqrt_sq (hR _).le] at h
    convert h using 1
    field_simp [(hR x).ne']
  have du (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t => -R t) (q x / R x) x := by simpa using! (dr x).neg
  have hu (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) : 0 ≤ q x / R x := div_nonneg (hq x) (hR x).le
  have iu := integrableOn_Ioi_deriv_of_nonneg' du hu hend.neg
  have eu := integral_Ioi_of_hasDerivAt_of_nonneg' du hu hend.neg
  simp only [neg_zero, zero_sub, neg_neg] at eu
  have hi : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), q x / M x ≤ q x / R x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact div_le_div_of_nonneg_left (hq x) (hR x) (hb x hx.out.le).1
  have im : IntegrableOn (fun t => q t / M t) (Ioi 0) := by
    refine iu.mono' hm ?_
    filter_upwards [hi, ae_restrict_mem measurableSet_Ioi] with x hx h0
    rwa [Real.norm_of_nonneg (div_nonneg (hq x) ((hR x).le.trans (hb x h0.out.le).1))]
  refine ⟨im, ?_, (integral_mono_ae im iu hi).trans_eq eu⟩
  rcases hC.eq_or_lt with h | h
  · subst C
    simp only [zero_mul, sub_zero]
    rw [← eu]
    apply integral_mono_ae iu im
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h0 := hb x hx.out.le
    rw [le_antisymm h0.1 (by simpa using h0.2)]
  have dl (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t => -R t + C * Real.log (R t + C)) (q x / (R x + C)) x := by
    have hp := add_pos (hR x) h
    convert (dr x).neg.add ((((dr x).add_const C).log hp.ne').const_mul C) using 1
    field_simp [hp.ne', (hR x).ne']
    ring
  have hl (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) : 0 ≤ q x / (R x + C) :=
    div_nonneg (hq x) (add_pos (hR x) h).le
  have lim := hend.neg.add (((hend.add_const C).log (by simpa using h.ne')).const_mul C)
  have il := integrableOn_Ioi_deriv_of_nonneg' dl hl lim
  have el := integral_Ioi_of_hasDerivAt_of_nonneg' dl hl lim
  have comp : (∫ t in Ioi (0 : ℝ), q t / (R t + C)) ≤ (∫ t in Ioi (0 : ℝ), q t / M t) := by
    apply integral_mono_ae il im
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have b := hb x hx.out.le
    exact div_le_div_of_nonneg_left (hq x) ((hR x).trans_le b.1) b.2
  rw [el] at comp
  rw [Real.log_div (add_pos (hR 0) h).ne' h.ne']
  simp only [neg_zero, zero_add] at comp
  linarith
-- END READER integral_window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A change of variable by a factor two absorbs the normalization √2. -/
def wave (a : E) (s : ℝ) : E := Real.exp ((-‖a‖ ^ 2 / 2) * s) • a

private theorem wave_mem (a : E) :
    MemLp (wave a) 2 (volume.restrict (Ioi 0)) := by
  by_cases h : a = 0
  · subst a
    rw [show wave (0 : E) = (0 : ℝ → E) by ext s; simp [wave]]
    exact MemLp.zero
  have hc : Continuous (wave a) := by unfold wave; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have he : (fun s => ‖wave a s‖ ^ 2) =
      (fun s : ℝ => Real.exp ((-‖a‖ ^ 2) * s) * ‖a‖ ^ 2) := by
    funext s
    rw [wave, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [he]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr h) 2)) 0).mul_const _

/-- The vector represented by the exponentially damped frequency. -/
def mode (a : E) : Lp E 2 (volume.restrict (Ioi (0 : ℝ))) := (wave_mem a).toLp (wave a)

-- BEGIN READER mode_inner
theorem mode_inner (a b : E) (ha : a ≠ 0) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2) * inner ℝ (mode a) (mode b) = 2 * inner ℝ a b := by
  have hp : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr ha) _) (sq_nonneg _)
  have hin : inner ℝ (mode a) (mode b) =
      ∫ s in Ioi (0 : ℝ), Real.exp ((-(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) * s) * inner ℝ a b := by
    rw [mode, mode, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(wave_mem a).coeFn_toLp, (wave_mem b).coeFn_toLp] with s h1 h2
    rw [h1, h2, wave, wave, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hn : -(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 < 0 := by linarith
  rw [hin, integral_mul_const, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero]
  field_simp [hp.ne']
-- END READER mode_inner
/-- Every nonzero frequency gives a unit vector. -/
-- BEGIN READER mode_norm
theorem mode_norm (a : E) (ha : a ≠ 0) : ‖mode a‖ = 1 := by
  have hi := mode_inner a a ha
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← two_mul] at hi
  have hh : ‖mode a‖ ^ 2 = 1 := by
    apply mul_left_cancel₀ (ne_of_gt (show 0 < 2 * ‖a‖ ^ 2 from
      mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr ha) _)))
    exact hi.trans (mul_one _).symm
  nlinarith [norm_nonneg (mode a)]
-- END READER mode_norm

variable {ι : Type*} [Fintype ι]

def weight (a : ι → E) (p : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  p i * Real.exp ((-‖a i‖ ^ 2) * t)

def mass (a : ι → E) (p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, weight a p t i

def slope (a : ι → E) (p : ι → ℝ) (t : ℝ) : E :=
  ∑ i, weight a p t i • a i

/-- This Hilbert vector records the spatial slopes at all later backwards times. -/
def tail (a : ι → E) (p : ι → ℝ) (t : ℝ) : Lp E 2 (volume.restrict (Ioi (0 : ℝ))) :=
  ∑ i, weight a p t i • mode (a i)

variable {a : ι → E} {p : ι → ℝ}

-- BEGIN READER tail_control
theorem tail_control (ha : ∀ i, a i ≠ 0) (hp : ∀ i, 0 ≤ p i) {t : ℝ} (ht : 0 ≤ t) :
    ‖tail a p t‖ ≤ mass a p t ∧
    mass a p t ≤ ‖tail a p t‖ + (mass a p 0 - ‖tail a p 0‖) := by
  have unit (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
      ‖∑ i, w i • mode (a i)‖ ≤ ∑ i, w i := by
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_of_nonneg (hw i), mode_norm _ (ha i), mul_one]
  have hd : ‖tail a p 0 - tail a p t‖ ≤ mass a p 0 - mass a p t := by
    simp only [tail, mass, ← Finset.sum_sub_distrib, ← sub_smul]
    refine unit (fun i => weight a p 0 i - weight a p t i) fun i => sub_nonneg.mpr ?_
    apply mul_le_mul_of_nonneg_left _ (hp i)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (sq_nonneg _))
  refine ⟨unit _ (fun i => mul_nonneg (hp i) (Real.exp_pos _).le), ?_⟩
  linarith [norm_sub_norm_le (tail a p 0) (tail a p t)]
-- END READER tail_control

/-- Differentiate the squared Hilbert norm using the inner products of modes. -/
-- BEGIN READER tail_deriv
theorem tail_deriv (ha : ∀ i, a i ≠ 0) (p : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ‖tail a p s‖ ^ 2) (-2 * ‖slope a p t‖ ^ 2) t := by
  have dw (i : ι) : HasDerivAt (fun s => weight a p s i)
      ((-‖a i‖ ^ 2) * weight a p t i) t := by
    unfold weight
    convert (((hasDerivAt_id' t).const_mul (-‖a i‖ ^ 2)).exp.const_mul (p i)) using 1
    ring
  simp only [tail, slope, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => ?_))
  convert (dw i).mul ((dw j).mul_const (inner ℝ (mode (a j)) (mode (a i)))) using 1
  linear_combination weight a p t i * weight a p t j * mode_inner (a j) (a i) (ha j)
-- END READER tail_deriv

private theorem tail_analytic (a : ι → E) (p : ι → ℝ) :
    AnalyticOnNhd ℝ (tail a p) univ := by
  intro t _
  unfold tail
  refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
  unfold weight
  exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp')).smul analyticAt_const

private theorem tail_lim (ha : ∀ i, a i ≠ 0) (p : ι → ℝ) :
    Tendsto (fun t => ‖tail a p t‖) atTop (𝓝 0) := by
  have h (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
      Tendsto (fun t => weight a p t i • mode (a i)) atTop (𝓝 0) := by
    have hn : -‖a i‖ ^ 2 < 0 := neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr (ha i)) _)
    have ht := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)
    simpa only [weight, Function.comp_def, id_eq, mul_zero, zero_smul]
      using (ht.const_mul (p i)).smul_const (mode (a i))
  simpa only [tail, Finset.sum_const_zero, norm_zero] using (tendsto_finsetSum _ h).norm
-- BEGIN READER tail_square
theorem tail_square (ha : ∀ i, a i ≠ 0) (p : ι → ℝ) (u : ℝ) :
    IntegrableOn (fun t => ‖slope a p t‖ ^ 2) (Ioi u) ∧
    ‖tail a p u‖ ^ 2 = 2 * ∫ t in Ioi u, ‖slope a p t‖ ^ 2 := by
  have hd (t : ℝ) (_ : t ∈ Ici u) :
      HasDerivAt (fun r => -‖tail a p r‖ ^ 2 / 2) (‖slope a p t‖ ^ 2) t := by
    convert (tail_deriv ha p t).neg.div_const 2 using 1
    ring
  have lim : Tendsto (fun r => -‖tail a p r‖ ^ 2 / 2) atTop (𝓝 0) := by
    simpa using (((tail_lim ha p).pow 2).neg.div_const 2)
  have hq (x : ℝ) (_ : x ∈ Ioi u) := sq_nonneg ‖slope a p x‖
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hq lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hq lim]
  ring
-- END READER tail_square

private theorem tail_zero (ha : ∀ i, a i ≠ 0) {x : ℝ} (hx : ‖tail a p x‖ = 0) :
    ∀ t : ℝ, tail a p t = 0 := by
  have hm : Antitone (fun t => ‖tail a p t‖ ^ 2) := by
    apply antitone_of_deriv_nonpos (fun t => (tail_deriv ha p t).differentiableAt)
    intro t
    rw [(tail_deriv ha p t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have he : tail a p =ᶠ[𝓝 (x + 1)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (show x < x + 1 by linarith)] with t ht
    have h := hm ht.le
    simp only [hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact norm_eq_zero.mp (by nlinarith)
  have hc := (tail_analytic a p).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ _) he
  exact fun t => hc (mem_univ t)

/-- The exact two-sided estimate for the finite positive sum.
Lean takes division by zero and the logarithm of zero to be zero.
Thus if the missing mass C is zero the last two bounds agree. -/
-- BEGIN READER finite_energy_bounds
theorem finite_energy_bounds (ha : ∀ i, a i ≠ 0) (hp : ∀ i, 0 ≤ p i) :
    let B := mass a p 0
    let L := Real.sqrt (2 * ∫ t in Ioi (0 : ℝ), ‖slope a p t‖ ^ 2)
    let C := B - L
    let energy := fun t => ‖slope a p t‖ ^ 2 / mass a p t
    IntegrableOn energy (Ioi 0) ∧ L ≤ B ∧
      L - C * Real.log (B / C) ≤ (∫ t in Ioi (0 : ℝ), energy t) ∧
      (∫ t in Ioi (0 : ℝ), energy t) ≤ L := by
  dsimp only
  rw [← (tail_square ha p 0).2, Real.sqrt_sq (norm_nonneg _)]
  have hl := (tail_control ha hp (le_refl 0)).1
  by_cases h : ‖tail a p 0‖ = 0
  · have hz (t : ℝ) : ‖slope a p t‖ ^ 2 = 0 := by
      have hd := tail_deriv ha p t
      simp_rw [tail_zero ha h] at hd
      have hb := hd.unique (hasDerivAt_const t (‖(0 : Lp E 2 (volume.restrict (Ioi (0 : ℝ))))‖ ^ 2))
      linarith
    have hn := h ▸ hl
    by_cases hb : mass a p 0 = 0
    · simp [hz, h, hb]
    · simp [hz, h, hb, hn]
  have hr (t : ℝ) : 0 < ‖tail a p t‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun ht => h ?_
    rw [tail_zero ha ht.symm 0, norm_zero]
  have hm : AEStronglyMeasurable (fun t => ‖slope a p t‖ ^ 2 / mass a p t)
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    have hg : Continuous (slope a p) := by unfold slope weight; fun_prop
    have hw : Continuous (mass a p) := by unfold mass weight; fun_prop
    exact (hg.norm.pow 2).measurable.div hw.measurable
  have hw := integral_window (sub_nonneg.mpr hl) hr (fun t => sq_nonneg ‖slope a p t‖)
    (tail_deriv ha p) (tail_lim ha p) (fun _ ht => tail_control ha hp ht) hm
  rw [add_sub_cancel] at hw
  exact ⟨hw.1, hl, hw.2⟩
-- END READER finite_energy_bounds

end RicciFlow.Bamler.EntropyEnergy
