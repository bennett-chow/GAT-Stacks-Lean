/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.PowerNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # L2 stability for means and square densities -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
/-- The squared real L2 seminorm is the actual second moment. -/
lemma lpNorm_two_sq_eq_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    (lpNorm f 2 μ) ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))]

/-- A finite extended seminorm bound provides membership and the corresponding real bound. -/
lemma memLp_lpNorm_le_of_eLpNorm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {p : ℝ≥0∞} {η : ℝ} (hη : 0 ≤ η)
    (hb : eLpNorm f p μ ≤ ENNReal.ofReal η) :
    MemLp f p μ ∧ lpNorm f p μ ≤ η := by
  refine ⟨hb.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [lpNorm, ENNReal.toReal_ofReal hη] using h

/-- A finite density domination transfers an L2 error with the exact square-root density factor. -/
lemma lpNorm_two_le_of_dominated_eLpNorm_le
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ ≤ c • ν) {f : X → ℝ}
    {η : ℝ} (hη : 0 ≤ η) (hb : eLpNorm f 2 ν ≤ ENNReal.ofReal η) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ (c ^ ((1 : ℝ) / 2)).toReal * η := by
  have h2 : eLpNorm f 2 μ ≤ c ^ ((1 : ℝ) / 2) * ENNReal.ofReal η := by
    have h := eLpNorm_le_of_measure_le_smul (f := f) (p := 2) hμ
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h
    change eLpNorm f 2 μ ≤ c ^ ((2 : ℝ)⁻¹) * eLpNorm f 2 ν at h
    simpa only [one_div] using h.trans (mul_le_mul_right hb _)
  have hc' : c ^ ((1 : ℝ) / 2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc
  have hfin : c ^ ((1 : ℝ) / 2) * ENNReal.ofReal η ≠ ⊤ :=
    ENNReal.mul_ne_top hc' ENNReal.ofReal_ne_top
  refine ⟨h2.trans_lt (lt_top_iff_ne_top.mpr hfin), ?_⟩
  have h := ENNReal.toReal_mono hfin h2
  simpa only [lpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη] using h
end MeasureTheory
namespace MeasureTheory
/-- The product L1 norm is bounded by the product of the two L2 norms. -/
lemma integral_abs_mul_le_lpNorm_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x * g x| ∂μ) ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  simpa only [ENNReal.toReal_ofNat, one_div, Real.norm_eq_abs, abs_mul] using h

/-- Square densities differ in L1 by at most the L2 error times the sum of norms. -/
lemma integral_abs_sq_sub_sq_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |(f x) ^ 2 - (g x) ^ 2| ∂μ) ≤
      lpNorm (fun x => f x - g x) 2 μ * (lpNorm f 2 μ + lpNorm g 2 μ) := by
  have h := integral_abs_mul_le_lpNorm_two (hf.sub hg) (hf.add hg)
  have he (x : X) : (f x - g x) * (f x + g x) = (f x) ^ 2 - (g x) ^ 2 := by ring
  simp only [Pi.sub_apply, Pi.add_apply, he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (lpNorm_add_le hf (g := g) (by norm_num)) lpNorm_nonneg)

/-- A quantitative L2 error controls the L1 error of square densities. -/
lemma integral_abs_sq_sub_sq_le_of_lpNorm_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : lpNorm (fun x => f x - g x) 2 μ ≤ δ) :
    (∫ x, |(f x) ^ 2 - (g x) ^ 2| ∂μ) ≤ δ * (2 * lpNorm g 2 μ + δ) := by
  have hn : lpNorm f 2 μ ≤ lpNorm g 2 μ + δ :=
    (lpNorm_le_lpNorm_add_lpNorm_sub' hg (by norm_num)).trans (add_le_add_right he _)
  have h := integral_abs_sq_sub_sq_le hf hg
  have h1 := mul_le_mul he (show lpNorm f 2 μ + lpNorm g 2 μ ≤ 2 * lpNorm g 2 μ + δ by linarith)
    (add_nonneg lpNorm_nonneg lpNorm_nonneg) hδ
  exact h.trans h1
end MeasureTheory
namespace MeasureTheory
/-- Bounded observables of square densities are stable under L2 perturbations. -/
lemma abs_integral_sq_mul_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g V : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hV : AEStronglyMeasurable V μ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂μ, ‖V x‖ ≤ B) :
    |(∫ x, (f x) ^ 2 * V x ∂μ) - (∫ x, (g x) ^ 2 * V x ∂μ)| ≤
      B * lpNorm (fun x => f x - g x) 2 μ *
        (2 * lpNorm g 2 μ + lpNorm (fun x => f x - g x) 2 μ) := by
  have hi := (hf.integrable_sq.sub hg.integrable_sq).abs
  rw [← integral_sub (hf.integrable_sq.mul_bdd hV hb) (hg.integrable_sq.mul_bdd hV hb)]
  apply abs_integral_le_integral_abs.trans
  have hm : (∫ x, |(f x) ^ 2 * V x - (g x) ^ 2 * V x| ∂μ) ≤
      B * (∫ x, |(f x) ^ 2 - (g x) ^ 2| ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      ((hf.integrable_sq.mul_bdd hV hb).sub (hg.integrable_sq.mul_bdd hV hb)).abs
      (hi.const_mul B)
    filter_upwards [hb] with x hx
    simp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul]
    rw [Real.norm_eq_abs] at hx
    nlinarith [abs_nonneg ((f x) ^ 2 - (g x) ^ 2)]
  have he := integral_abs_sq_sub_sq_le_of_lpNorm_sub_le hf hg lpNorm_nonneg le_rfl
  exact hm.trans (by nlinarith [mul_le_mul_of_nonneg_left he hB])

/-- Bounded weighted second moments converge under L2 convergence. -/
lemma tendsto_integral_sq_mul_of_lpNorm_sub_tendsto_zero
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ι → X → ℝ} {g V : X → ℝ} {l : Filter ι}
    (hF : ∀ i, MemLp (F i) 2 μ) (hg : MemLp g 2 μ)
    (hV : AEStronglyMeasurable V μ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂μ, ‖V x‖ ≤ B)
    (he : Tendsto (fun i => lpNorm (fun x => F i x - g x) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, (F i x) ^ 2 * V x ∂μ) l (𝓝 (∫ x, (g x) ^ 2 * V x ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Tendsto (fun i => B * lpNorm (fun x => F i x - g x) 2 μ *
      (2 * lpNorm g 2 μ + lpNorm (fun x => F i x - g x) 2 μ)) l (𝓝 0) := by
    simpa using (he.const_mul B).mul
      ((tendsto_const_nhds : Tendsto (fun _ : ι => 2 * lpNorm g 2 μ) l (𝓝 _)).add he)
  exact squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _))
    (Eventually.of_forall (fun i => by
      simpa only [Real.norm_eq_abs] using abs_integral_sq_mul_sub_le (hF i) hg hV hB hb)) hu
end MeasureTheory
namespace MeasureTheory
/-- On a probability space the mean error is bounded by the L2 error. -/
lemma abs_integral_sub_le_lpNorm_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ lpNorm (fun x => f x - g x) 2 μ := by
  have hfi := hf.integrable (by norm_num)
  have hgi := hg.integrable (by norm_num)
  rw [← integral_sub hfi hgi]
  have h : (∫ x, |f x - g x| ∂μ) = lpNorm (fun x => f x - g x) 1 μ := by
    simpa only [Pi.sub_apply, Pi.sub_def, Real.norm_eq_abs] using
      (lpNorm_one_eq_integral_norm (hf.sub hg).aestronglyMeasurable).symm
  exact abs_integral_le_integral_abs.trans
    (h.le.trans (lpNorm_mono_exponent_of_memLp (hf.sub hg) (by norm_num)))
/-- Means converge under probability L2 convergence. -/
lemma tendsto_integral_of_lpNorm_two_sub_tendsto_zero
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : ι → X → ℝ} {g : X → ℝ} {l : Filter ι}
    (hF : ∀ i, MemLp (F i) 2 μ) (hg : MemLp g 2 μ)
    (he : Tendsto (fun i => lpNorm (fun x => F i x - g x) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _))
    (Eventually.of_forall (fun i => by
      simpa only [Real.norm_eq_abs] using abs_integral_sub_le_lpNorm_two (hF i) hg)) he
end MeasureTheory
