/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.FixedPoleTelescoping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity

/-! # Capped shifted comparison at one fixed heat lag -/

noncomputable section
open MeasureTheory Set
namespace DifferentialGeometry.PDE.RicciFlow
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The later spatial parameter supplies the variance. Physical time is fixed. -/
def shiftedRowInputs (μ : ℝ → Measure Ω) (j : ℝ) (V : Ω → ℝ) : Prop :=
  0 ≤ j ∧ Measurable V ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |V x| ≤ M) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (μ t)) ∧
  (∫ x, V x ∂μ 0) = 0 ∧
  (∀ t ∈ Icc (0 : ℝ) 1, (∫ x, V x ∂μ t) ≤ j ^ 2 * t ∧
    (∫ x, V x ^ 2 ∂μ t) - (∫ x, V x ∂μ t) ^ 2 ≤ 2 * j ^ 2) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    ∀ (W : Ω → ℝ) (M : ℝ), Measurable W → 0 ≤ M → (∀ x, |W x| ≤ M) →
    ((∫ x, W x ∂μ t) - ∫ x, W x ∂μ s) ^ 2 ≤
      (j * (t - s)) ^ 2 * (((∫ x, W x ^ 2 ∂μ t) - (∫ x, W x ∂μ t) ^ 2) / 2 +
        2 * j * M ^ 2 * (t - s))

/-- Every bounded nonnegative observable can be chosen after fixing the rows. -/
def shiftedHeatContract (μ : ℝ → Measure Ω) (j : ℝ) (V : Ω → ℝ) : Prop :=
  shiftedRowInputs μ j V →
  ∀ (Z : Ω → ℝ) (N C : ℝ), Measurable Z → 0 ≤ N → 1 ≤ C →
    (∀ x, 0 ≤ Z x) → (∀ x, Z x ≤ N) →
    let e := j ^ 2 - ∫ x, V x ∂μ 1
    0 ≤ e ∧
    (∫ x, min (Real.exp (V x / 2 - j ^ 2 / 4)) C * Z x ∂μ 0) ≤
      2 * (∫ x, Z x ∂μ 1) + N * C * e

private lemma int_bdd {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

private lemma int_sq {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) : Integrable (fun x => f x ^ 2) ν := by
  refine int_bdd (hf.pow_const 2) (B := B ^ 2) fun x => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

private lemma variance_nonneg {ν : Measure Ω} [IsProbabilityMeasure ν] {W : Ω → ℝ}
    (hi : Integrable W ν) (h₂ : Integrable (fun x => W x ^ 2) ν) :
    0 ≤ (∫ x, W x ^ 2 ∂ν) - (∫ x, W x ∂ν) ^ 2 := by
  let m := ∫ x, W x ∂ν
  have h : (∫ x, 2 * m * W x ∂ν) ≤ ∫ x, W x ^ 2 + m ^ 2 ∂ν :=
    integral_mono (hi.const_mul _) (h₂.add (integrable_const _))
      (fun x => by linarith only [sq_nonneg (W x - m)])
  rw [integral_const_mul, integral_add h₂ (integrable_const _), integral_const,
    probReal_univ, one_smul] at h
  dsimp only [m] at h
  linarith only [h]

private lemma linear_edge {j M h v d : ℝ} (hj : 0 ≤ j) (hh : 0 ≤ h) (hv : 0 ≤ v)
    (he : d ^ 2 ≤ (j * h) ^ 2 * (v / 2 + 2 * j * M ^ 2 * h)) :
    d ≤ h * (j ^ 2 / 2 + v / 4) + j * M ^ 2 * h ^ 2 := by
  let D := v / 2 + 2 * j * M ^ 2 * h
  have hd : 0 ≤ D := by unfold D; positivity
  have hsq : d ^ 2 ≤ (h * (j ^ 2 + D) / 2) ^ 2 := by
    apply he.trans
    change (j * h) ^ 2 * D ≤ _
    linarith only [sq_nonneg (h * (j ^ 2 - D))]
  have hle := le_of_sq_le_sq hsq (by positivity)
  unfold D at hle
  linarith only [hle]

private def tilt (j A v s : ℝ) : ℝ :=
  A * Real.exp (s / 2 - s * v / 2 + j ^ 2 * s ^ 2 / 4)

private lemma cancel_step {j A v s t m : ℝ} (hst : s ≤ t) (hm : m ≤ j ^ 2 * t)
    (hr : 0 ≤ tilt j A v s) (hb : tilt j A v s ≤ 2) :
    let h := t - s
    let R := tilt j A v s
    h / 4 * (v - R) ^ 2 - (tilt j A v t - R) ≤
      h / 4 * v ^ 2 - h * m / 2 * R + j ^ 2 * h ^ 2 / 2 := by
  intro h R
  have hh : 0 ≤ h := sub_nonneg.mpr hst
  let z := h * (1 / 2 - v / 2 + j ^ 2 * (s + t) / 4)
  have hx : R * (z + 1) ≤ tilt j A v t := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hr).trans
    dsimp only [R, tilt, z, h]
    rw [mul_assoc, ← Real.exp_add]
    exact le_of_eq (congrArg (fun y => A * Real.exp y) (by ring))
  have h₁ : 0 ≤ h * R * (2 - R) := mul_nonneg (mul_nonneg hh hr) (sub_nonneg.mpr hb)
  have h₂ : 0 ≤ h * R * (j ^ 2 * t - m) :=
    mul_nonneg (mul_nonneg hh hr) (sub_nonneg.mpr hm)
  have h₃ : 0 ≤ j ^ 2 * h ^ 2 * (2 - R) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hb)
  dsimp only [z, h] at hx h₁ h₂ h₃ ⊢
  linarith only [hx, h₁, h₂, h₃]

private lemma integrated_step {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V R T : Ω → ℝ} {j h : ℝ} (hh : 0 ≤ h)
    (hv : Integrable V ν) (hr : Integrable R ν) (ht : Integrable T ν)
    (hv₂ : Integrable (fun x => V x ^ 2) ν)
    (hw₂ : Integrable (fun x => (V x - R x) ^ 2) ν)
    (hm : (∫ x, V x ^ 2 ∂ν) - (∫ x, V x ∂ν) ^ 2 ≤ 2 * j ^ 2)
    (hc : ∀ x, h / 4 * (V x - R x) ^ 2 - (T x - R x) ≤
      h / 4 * V x ^ 2 - h * (∫ y, V y ∂ν) / 2 * R x + j ^ 2 * h ^ 2 / 2) :
    h / 4 * ((∫ x, (V x - R x) ^ 2 ∂ν) - (∫ x, V x - R x ∂ν) ^ 2) -
      ((∫ x, T x ∂ν) - ∫ x, R x ∂ν) ≤ h / 2 * j ^ 2 + j ^ 2 * h ^ 2 / 2 := by
  let m := ∫ x, V x ∂ν
  have hl := (hw₂.const_mul (h / 4)).sub (ht.sub hr)
  have hr' := (hv₂.const_mul (h / 4)).sub (hr.const_mul (h * m / 2))
  have he := integral_mono hl (hr'.add (integrable_const (j ^ 2 * h ^ 2 / 2))) hc
  rw [integral_sub' (hw₂.const_mul _) (ht.sub hr), integral_add' hr' (integrable_const _),
    integral_sub' (hv₂.const_mul _) (hr.const_mul _), integral_sub' ht hr, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul] at he
  rw [integral_sub hv hr]
  dsimp only [m] at he
  linarith only [he, mul_le_mul_of_nonneg_left hm hh,
    mul_nonneg hh (sq_nonneg (∫ x, R x ∂ν))]

private lemma tilt_meas {A V : Ω → ℝ} {j s : ℝ}
    (ha : Measurable A) (hv : Measurable V) :
    Measurable (fun x => tilt j (A x) (V x) s) := by
  exact ha.mul ((measurable_const.sub ((measurable_const.mul hv).div_const _)).add
    measurable_const).exp

omit [MeasurableSpace Ω] in
private lemma tilt_bound {R : Ω → ℝ} (h : ∀ x, R x ∈ Icc (0 : ℝ) 2) (x : Ω) :
    |R x| ≤ 2 := by
  rw [abs_of_nonneg (h x).1]
  exact (h x).2

private lemma tilt_transfer {μ : ℝ → Measure Ω} {j : ℝ} {V A : Ω → ℝ}
    (h : shiftedRowInputs μ j V) (ha : Measurable A)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, tilt j (A x) (V x) t ∈ Icc (0 : ℝ) 2) :
    (∫ x, A x ∂μ 0) ≤ (∫ x, tilt j (A x) (V x) 1 ∂μ 1) +
      (j ^ 2 - ∫ x, V x ∂μ 1) := by
  obtain ⟨hj, hv, ⟨M, hm, hvb⟩, hp, h₀, hmom, hedge⟩ := h
  let R := fun (t : ℝ) x => tilt j (A x) (V x) t
  let F := fun t => (∫ x, V x - R t x ∂μ t) - j ^ 2 * t
  let K := j * (M + 2) ^ 2 + j ^ 2 / 2
  have hR (t : ℝ) : Measurable (R t) := tilt_meas ha hv
  have hanti : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_increment_bound (Q := fun t => K * t)
    intro s t hs hst ht
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
    have := hp t ht'
    have hh := sub_nonneg.mpr hst
    let W := fun x => V x - R s x
    have hw : Measurable W := hv.sub (hR s)
    have hw' (x : Ω) : |W x| ≤ M + 2 :=
      (abs_sub _ _).trans (add_le_add (hvb x) (tilt_bound (hb s hs') x))
    have hw₂ : Integrable (fun x => W x ^ 2) (μ t) := int_sq hw hw'
    have hv' : Integrable V (μ t) := int_bdd hv hvb
    have hr : Integrable (R s) (μ t) := int_bdd (hR s) (tilt_bound (hb s hs'))
    have hr' : Integrable (R t) (μ t) := int_bdd (hR t) (tilt_bound (hb t ht'))
    obtain ⟨hme, hm₂⟩ := hmom t ht'
    have he := linear_edge hj hh (variance_nonneg (int_bdd hw hw') hw₂)
      (hedge s t hs hst ht W (M + 2) hw (by positivity) hw')
    have hi := integrated_step hh hv' hr hr' (int_sq hv hvb) hw₂ hm₂
      (fun x => cancel_step hst hme (hb s hs' x).1 (hb s hs' x).2)
    dsimp only [W] at he
    dsimp only [F, K]
    rw [integral_sub hv' hr] at he hi
    rw [integral_sub hv' hr']
    linarith only [he, hi]
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₀' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hp₀ := hp 0 h₀'
  have hp₁ := hp 1 h₁
  have he := hanti h₀' h₁ zero_le_one
  have hr₀ : R 0 = A := by ext x; simp [R, tilt]
  dsimp only [F] at he
  rw [integral_sub (int_bdd hv hvb) (int_bdd (hR 1) (tilt_bound (hb 1 h₁))),
    integral_sub (int_bdd hv hvb) (int_bdd (hR 0) (tilt_bound (hb 0 h₀'))),
    h₀, hr₀] at he
  change _ ≤ (∫ x, R 1 x ∂μ 1) + _
  linarith only [he]

private lemma exp_half : Real.exp (1 / 2) ≤ 2 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / 2 : ℝ)))
    (Real.exp_pos (1 / 2)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith only [h]

private lemma tilt_end {j A v z : ℝ} (ha : 0 ≤ A)
    (he : A * Real.exp (-(v / 2 - j ^ 2 / 4)) ≤ z) :
    tilt j A v 1 ≤ 2 * z := by
  unfold tilt
  rw [show (1 : ℝ) / 2 - 1 * v / 2 + j ^ 2 * 1 ^ 2 / 4 =
    -(v / 2 - j ^ 2 / 4) + 1 / 2 by ring, Real.exp_add, ← mul_assoc, mul_comm (2 : ℝ)]
  exact mul_le_mul he exp_half (Real.exp_pos _).le
    ((mul_nonneg ha (Real.exp_pos _).le).trans he)

private lemma tilt_range {j A v s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ A) (ha₁ : A ≤ 1) (hb : A * Real.exp (-(v / 2 - j ^ 2 / 4)) ≤ 1) :
    tilt j A v s ∈ Icc (0 : ℝ) 2 := by
  refine ⟨mul_nonneg ha (Real.exp_pos _).le, ?_⟩
  have hq := mul_nonneg (sq_nonneg j) (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
  rcases le_total (1 / 2 - v / 2 + j ^ 2 / 4) 0 with h | h
  · have he : s / 2 - s * v / 2 + j ^ 2 * s ^ 2 / 4 ≤ 0 := by
      linarith only [hq, mul_nonpos_of_nonneg_of_nonpos hs.1 h]
    exact (mul_le_mul ha₁ (Real.exp_le_one_iff.mpr he) (Real.exp_pos _).le
      zero_le_one).trans (by norm_num)
  · have he : s / 2 - s * v / 2 + j ^ 2 * s ^ 2 / 4 ≤
        1 / 2 - 1 * v / 2 + j ^ 2 * 1 ^ 2 / 4 := by
      linarith only [hq, mul_nonneg (sub_nonneg.mpr hs.2) h]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) ha).trans
      ((tilt_end ha hb).trans (by norm_num))

private lemma initial_factor {N C z u : ℝ} (hn : 0 < N) (hc : 1 ≤ C)
    (hz : 0 ≤ z) (hb : z ≤ N) :
    let A := min (Real.exp u) C * z / (N * C)
    0 ≤ A ∧ A ≤ 1 ∧ A * Real.exp (-u) ≤ z / (N * C) ∧ z / (N * C) ≤ 1 := by
  intro A
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hp : 0 < N * C := by positivity
  refine ⟨by dsimp only [A]; positivity, ?_, ?_, (div_le_one hp).mpr
    (hb.trans (le_mul_of_one_le_right hn.le hc))⟩
  · apply (div_le_one hp).mpr
    rw [mul_comm N]
    exact mul_le_mul (min_le_right _ _) hb hz hc'.le
  · unfold A
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hp.le
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left (Real.exp u) C) hz) (Real.exp_pos (-u)).le).trans
    rw [mul_comm (Real.exp u), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- One-sided comparison with error linear in the longitudinal deficit. -/
theorem shifted_heat_comparison (μ : ℝ → Measure Ω) (j : ℝ) (V : Ω → ℝ) :
    shiftedHeatContract μ j V := by
  intro h Z N C hz hn hc hz₀ hz₁ e
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp := h.2.2.2.1 1 h₁
  have hm := (h.2.2.2.2.2.1 1 h₁).1
  refine ⟨sub_nonneg.mpr (by simpa using hm), ?_⟩
  rcases hn.eq_or_lt with hn | hn
  · have hZ : Z = fun _ => 0 := funext fun x => le_antisymm
      ((hz₁ x).trans hn.ge) (hz₀ x)
    simp [hZ, ← hn]
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hnc : 0 < N * C := mul_pos hn hc'
  let A := fun x => min (Real.exp (V x / 2 - j ^ 2 / 4)) C * Z x / (N * C)
  have ha : Measurable A :=
    ((((h.2.1.div_const 2).sub_const _).exp.min measurable_const).mul hz).div_const _
  have hf (x : Ω) : 0 ≤ A x ∧ A x ≤ 1 ∧
      A x * Real.exp (-(V x / 2 - j ^ 2 / 4)) ≤ Z x / (N * C) ∧ Z x / (N * C) ≤ 1 :=
    initial_factor hn hc (hz₀ x) (hz₁ x)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Ω) :
      tilt j (A x) (V x) t ∈ Icc (0 : ℝ) 2 :=
    tilt_range ht (hf x).1 (hf x).2.1 ((hf x).2.2.1.trans (hf x).2.2.2)
  have hi : Integrable Z (μ 1) := int_bdd hz
    (B := N) fun x => by rw [abs_of_nonneg (hz₀ x)]; exact hz₁ x
  have he : (∫ x, tilt j (A x) (V x) 1 ∂μ 1) ≤ ∫ x, 2 * (Z x / (N * C)) ∂μ 1 :=
    integral_mono (int_bdd (tilt_meas ha h.2.1) (tilt_bound (hb 1 h₁)))
      ((hi.div_const _).const_mul _) fun x => tilt_end (hf x).1 (hf x).2.2.1
  have hh := (tilt_transfer h ha hb).trans (add_le_add_left he _)
  dsimp only [A] at hh
  rw [integral_div, integral_const_mul, integral_div] at hh
  have hfinal := (div_le_iff₀ hnc).mp hh
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hnc.ne'] at hfinal
  dsimp only [e]
  linarith only [hfinal]

end DifferentialGeometry.PDE.RicciFlow
end
