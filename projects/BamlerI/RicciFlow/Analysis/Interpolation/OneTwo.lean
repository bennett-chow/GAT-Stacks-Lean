/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Interpolation.ComplexNorming
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Finite-measure interpolation between one and two

The analytic deformation uses a fixed phase and zero-preserving coefficients.
All deformations belong to the same L2 space; no measure is normalized.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Finset
open scoped ENNReal
local notation α " →ₛ " β => SimpleFunc α β

namespace MeasureTheory.OneTwo

private def coefficient (a : ℂ) (A B : ℝ) (z : ℂ) : ℂ :=
  if a = 0 then 0 else a / (‖a‖ : ℂ) *
    Complex.exp (((A : ℂ) + (B : ℂ) * z) * (Real.log ‖a‖ : ℂ))

private theorem coefficient_differentiable (a : ℂ) (A B : ℝ) :
    Differentiable ℂ (coefficient a A B) := by
  change Differentiable ℂ (fun z : ℂ => coefficient a A B z)
  by_cases ha : a = 0
  · simp only [coefficient, ha, ↓reduceIte]
    exact differentiable_const _
  · simp only [coefficient, ha, ↓reduceIte]
    fun_prop

private theorem norm_coefficient {a : ℂ} (ha : a ≠ 0) (A B : ℝ) (z : ℂ) :
    ‖coefficient a A B z‖ = ‖a‖ ^ (A + B * z.re) := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [coefficient, ha, ↓reduceIte, norm_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne', one_mul,
    Complex.norm_exp, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
    mul_zero, add_zero]
  rw [Real.rpow_def_of_pos hn]
  congr 1
  ring

private theorem coefficient_at {a : ℂ} {A B t : ℝ} (ht : A + B * t = 1) :
    coefficient a A B t = a := by
  by_cases ha : a = 0
  · simp [coefficient, ha]
  · have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have he : (A : ℂ) + (B : ℂ) * (t : ℂ) = 1 := by exact_mod_cast ht
    simp only [coefficient, ha, ↓reduceIte, he, one_mul,
      ← Complex.ofReal_exp, Real.exp_log hn]
    exact div_mul_cancel₀ a (Complex.ofReal_ne_zero.mpr hn.ne')

private theorem norm_coefficient_le (a : ℂ) (A B : ℝ) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ‖coefficient a A B z‖ ≤ Real.exp (|A * Real.log ‖a‖| + |B * Real.log ‖a‖|) := by
  by_cases ha : a = 0
  · simp only [coefficient, ha, ↓reduceIte, norm_zero]
    positivity
  · rw [norm_coefficient ha, Real.rpow_def_of_pos (norm_pos_iff.mpr ha)]
    apply Real.exp_le_exp.mpr
    have hterm : B * Real.log ‖a‖ * z.re ≤ |B * Real.log ‖a‖| := by
      calc
        B * Real.log ‖a‖ * z.re ≤ |B * Real.log ‖a‖| * z.re :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hz.1
        _ ≤ |B * Real.log ‖a‖| := mul_le_of_le_one_right (abs_nonneg _) hz.2
    nlinarith [le_abs_self (A * Real.log ‖a‖)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

private def level (f : α →ₛ ℂ) (a : ℂ) : Lp ℂ 2 μ :=
  indicatorConstLp 2 (f.measurableSet_fiber a) (measure_ne_top μ _) 1

private def family (f : α →ₛ ℂ) (A B : ℝ) (z : ℂ) : Lp ℂ 2 μ :=
  ∑ a ∈ f.range, coefficient a A B z • level f a

private theorem family_coe (f : α →ₛ ℂ) (A B : ℝ) (z : ℂ) :
    ⇑(family (μ := μ) f A B z) =ᵐ[μ] fun x => coefficient (f x) A B z := by
  classical
  have hsum := Lp.coeFn_finsetSum f.range
    (fun a => coefficient a A B z • level (μ := μ) f a)
  refine hsum.trans ?_
  have hlevel (a : ℂ) :
      ⇑(coefficient a A B z • level (μ := μ) f a) =ᵐ[μ]
        fun x => coefficient a A B z * (if f x = a then 1 else 0) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := f.measurableSet_fiber a)
      (hμs := measure_ne_top μ _) (c := (1 : ℂ))] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, level] at *
    rw [hx]
    simp [Set.indicator_apply]
  refine (eventuallyEq_sum (fun a (_ : a ∈ f.range) => hlevel a)).trans ?_
  exact Eventually.of_forall (fun x => by
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun hx => (hx (f.mem_range_self x)).elim)

private theorem family_differentiable (f : α →ₛ ℂ) (A B : ℝ) :
    Differentiable ℂ (family (μ := μ) f A B) := by
  classical
  unfold family
  exact Differentiable.fun_sum (fun a _ =>
    (coefficient_differentiable a A B).smul_const (level f a))

private theorem family_at (f : α →ₛ ℂ) {A B t : ℝ} (ht : A + B * t = 1) :
    family (μ := μ) f A B t = (f.memLp_of_isFiniteMeasure 2 μ).toLp f := by
  apply Lp.ext
  refine (family_coe f A B t).trans ?_
  simp_rw [coefficient_at ht]
  exact (MemLp.coeFn_toLp _).symm

private theorem norm_family_le (f : α →ₛ ℂ) (A B : ℝ) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ‖family (μ := μ) f A B z‖ ≤
      ∑ a ∈ f.range, Real.exp (|A * Real.log ‖a‖| + |B * Real.log ‖a‖|) *
        ‖level (μ := μ) f a‖ := by
  classical
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_coefficient_le a A B hz) (norm_nonneg _)

private theorem lpNorm_family (f : α →ₛ ℂ) (A B : ℝ) (z : ℂ) (r : ℝ≥0∞)
    (he : 0 < A + B * z.re) :
    lpNorm (family (μ := μ) f A B z) r μ =
      lpNorm f (r * ENNReal.ofReal (A + B * z.re)) μ ^ (A + B * z.re) := by
  have hpow : AEStronglyMeasurable (fun x => ‖f x‖ ^ (A + B * z.re)) μ := by
    exact (f.aestronglyMeasurable.aemeasurable.norm.pow_const _).aestronglyMeasurable
  rw [← toReal_eLpNorm, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hpow ?_]
  · rw [eLpNorm_norm_rpow f f.aestronglyMeasurable he, ← ENNReal.toReal_rpow,
      toReal_eLpNorm]
  · filter_upwards [family_coe (μ := μ) f A B z] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hfx : f x = 0
    · simp [coefficient, hfx, Real.zero_rpow he.ne']
    · exact norm_coefficient hfx A B z

private theorem family_left_test_bound (f : α →ₛ ℂ) (B : ℝ) {z : ℂ}
    (hz : z.re = 0) : ∀ᵐ x ∂μ, ‖family (μ := μ) f 0 B z x‖ ≤ 1 := by
  filter_upwards [family_coe (μ := μ) f 0 B z] with x hx
  rw [hx]
  by_cases hfx : f x = 0
  · simp [coefficient, hfx]
  · simp [norm_coefficient hfx, hz]

omit [IsFiniteMeasure μ] in
private theorem norm_pairing_le {r s : ℝ} (hrs : r.HolderConjugate s)
    {f g : α → ℂ} (hf : MemLp f (ENNReal.ofReal r) μ)
    (hg : MemLp g (ENNReal.ofReal s) μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f (ENNReal.ofReal r) μ *
      lpNorm g (ENNReal.ofReal s) μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul]
  rw [lpNorm_eq_integral_norm_rpow_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr hrs.left_pos)) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr hrs.right_pos)) ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hrs.nonneg, ENNReal.toReal_ofReal hrs.symm.nonneg]
  simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq hrs hf hg

private def pairing : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2

omit [IsFiniteMeasure μ] in
private theorem pairing_eq (f g : Lp ℂ 2 μ) :
    pairing (μ := μ) f g = ∫ x, f x * g x ∂μ := by
  exact ContinuousLinearMap.lpPairing_eq_integral _ _ _

omit [IsFiniteMeasure μ] in
private theorem norm_pairing_two (f g : Lp ℂ 2 μ) :
    ‖pairing (μ := μ) f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [pairing_eq, Lp.norm_def, Lp.norm_def, toReal_eLpNorm, toReal_eLpNorm]
  simpa only [ENNReal.ofReal_ofNat] using
    norm_pairing_le Real.HolderConjugate.two_two
      (f := f) (g := g) (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)

private theorem norm_pairing_one (f g : Lp ℂ 2 μ)
    (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) :
    ‖pairing (μ := μ) f g‖ ≤ lpNorm f 1 μ := by
  rw [pairing_eq, lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hf1 : Integrable f μ := memLp_one_iff_integrable.mp
    ((Lp.memLp f).mono_exponent (by norm_num))
  refine integral_mono_ae ((Lp.memLp f).integrable_mul (Lp.memLp g)).norm hf1.norm ?_
  filter_upwards [hg] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

private theorem family_two_le_one (f : α →ₛ ℂ) {p A B : ℝ} (hp : 0 < p)
    (hf : lpNorm f (ENNReal.ofReal p) μ ≤ 1) (z : ℂ)
    (he : 2 * (A + B * z.re) = p) : ‖family (μ := μ) f A B z‖ ≤ 1 := by
  have hepos : 0 < A + B * z.re := by linarith
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_family f A B z 2 hepos]
  have he' : (2 : ℝ≥0∞) * ENNReal.ofReal (A + B * z.re) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), he]
  rw [he']
  exact Real.rpow_le_one lpNorm_nonneg hf hepos.le

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]

private theorem simple_pairing_unit
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {M0 M1 p : ℝ}
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ f : Lp ℂ 2 μ, lpNorm (T f) 1 ν ≤ M0 * lpNorm f 1 μ)
    (h1 : ‖T‖ ≤ M1) (hp1 : 1 < p) (hp2 : p < 2)
    (f : α →ₛ ℂ) (g : β →ₛ ℂ)
    (hf : lpNorm f (ENNReal.ofReal p) μ ≤ 1)
    (hg : lpNorm g (ENNReal.ofReal (p / (p - 1))) ν ≤ 1) :
    ‖pairing (T ((f.memLp_of_isFiniteMeasure 2 μ).toLp f))
      ((g.memLp_of_isFiniteMeasure 2 ν).toLp g)‖ ≤
      M0 ^ (2 / p - 1) * M1 ^ (2 - 2 / p) := by
  classical
  let q := p / (p - 1)
  let t := 2 - 2 / p
  have hp : 0 < p := by linarith
  have hq : 0 < q := div_pos hp (by linarith)
  have ht0 : 0 < t := by dsimp [t]; rw [sub_pos, div_lt_iff₀ hp]; linarith
  have ht1 : t < 1 := by
    have hd : 1 < 2 / p := (lt_div_iff₀ hp).mpr (by linarith)
    dsimp [t]
    linarith
  have hft : p + (-p / 2) * t = 1 := by dsimp [t]; field_simp; ring
  have hgt : 0 + (q / 2) * t = 1 := by
    dsimp [q, t]
    field_simp [hp.ne', (sub_pos.mpr hp1).ne']
    ring
  let F : ℂ → ℂ := fun z =>
    pairing (T (family (μ := μ) f p (-p / 2) z)) (family (μ := ν) g 0 (q / 2) z)
  have hd : Differentiable ℂ F := by
    have hdf := T.differentiable.comp (family_differentiable (μ := μ) f p (-p / 2))
    have hdg := family_differentiable (μ := ν) g 0 (q / 2)
    intro z
    exact ((pairing (μ := ν)).hasFDerivAt_of_bilinear
      (hdf z).hasFDerivAt (hdg z).hasFDerivAt).differentiableAt
  let C := fun (s : ℂ) (A B : ℝ) => Real.exp (|A * Real.log ‖s‖| + |B * Real.log ‖s‖|)
  let Cf := ∑ a ∈ f.range, C a p (-p / 2) * ‖level (μ := μ) f a‖
  let Cg := ∑ a ∈ g.range, C a 0 (q / 2) * ‖level (μ := ν) g a‖
  have hCf : 0 ≤ Cf := Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hB : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨‖T‖ * Cf * Cg, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hfz := norm_family_le (μ := μ) f p (-p / 2) hz
    have hgz := norm_family_le (μ := ν) g 0 (q / 2) hz
    exact (norm_pairing_two _ _).trans <| mul_le_mul
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hfz (norm_nonneg T)))
      hgz (norm_nonneg _) (mul_nonneg (norm_nonneg T) hCf)
  have hleft (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {(0 : ℝ)}) : ‖F z‖ ≤ M0 := by
    have hz' : z.re = 0 := hz
    have hfnorm : lpNorm (family (μ := μ) f p (-p / 2) z) 1 μ ≤ 1 := by
      have he : 0 < p + (-p / 2) * z.re := by rw [hz']; simpa using hp
      rw [lpNorm_family f p (-p / 2) z 1 he, hz', mul_zero, add_zero, one_mul]
      exact Real.rpow_le_one lpNorm_nonneg hf hp.le
    exact (norm_pairing_one _ _ (family_left_test_bound g (q / 2) hz')).trans
      ((h0 _).trans (mul_le_of_le_one_right hM0 hfnorm))
  have hright (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {(1 : ℝ)}) : ‖F z‖ ≤ M1 := by
    have hz' : z.re = 1 := hz
    have hfnorm := family_two_le_one f (A := p) (B := -p / 2) hp hf z (by rw [hz']; ring)
    have hgnorm := family_two_le_one g (A := 0) (B := q / 2) hq hg z (by rw [hz']; ring)
    have hT : ‖T (family (μ := μ) f p (-p / 2) z)‖ ≤ M1 :=
      (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
        (mul_le_of_le_one_right hM1 hfnorm))
    exact (norm_pairing_two _ _).trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans
      (mul_le_of_le_one_right hM1 hgnorm))
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    F (z := (t : ℂ)) ⟨ht0.le, ht1.le⟩ hd.diffContOnCl hB hleft hright
  dsimp only [F] at h
  rw [family_at f hft, family_at g hgt] at h
  simpa only [Complex.ofReal_re, t, show 1 - (2 - 2 / p) = 2 / p - 1 by ring] using h

private theorem simple_toLp_eq_zero (f : α →ₛ ℂ) {p : ℝ} (hp : 0 < p)
    (hf : lpNorm f (ENNReal.ofReal p) μ = 0) :
    (f.memLp_of_isFiniteMeasure 2 μ).toLp f = 0 := by
  have hae := (lpNorm_eq_zero (f.memLp_of_isFiniteMeasure (ENNReal.ofReal p) μ)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hp))).mp hf
  exact ((f.memLp_of_isFiniteMeasure 2 μ).toLp_congr MemLp.zero hae).trans
    (MemLp.toLp_zero _)

private theorem simple_toLp_smul (f : α →ₛ ℂ) (c : ℂ) :
    ((c • f).memLp_of_isFiniteMeasure 2 μ).toLp (c • f) =
      c • (f.memLp_of_isFiniteMeasure 2 μ).toLp f := by
  exact MemLp.toLp_const_smul c (f.memLp_of_isFiniteMeasure 2 μ)

private theorem simple_pairing
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {M0 M1 p : ℝ}
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ f : Lp ℂ 2 μ, lpNorm (T f) 1 ν ≤ M0 * lpNorm f 1 μ)
    (h1 : ‖T‖ ≤ M1) (hp1 : 1 < p) (hp2 : p < 2)
    (f : α →ₛ ℂ) (g : β →ₛ ℂ) :
    ‖pairing (T ((f.memLp_of_isFiniteMeasure 2 μ).toLp f))
      ((g.memLp_of_isFiniteMeasure 2 ν).toLp g)‖ ≤
      M0 ^ (2 / p - 1) * M1 ^ (2 - 2 / p) *
        lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal (p / (p - 1))) ν := by
  let a := lpNorm f (ENNReal.ofReal p) μ
  let b := lpNorm g (ENNReal.ofReal (p / (p - 1))) ν
  have ha0 : 0 ≤ a := lpNorm_nonneg
  have hb0 : 0 ≤ b := lpNorm_nonneg
  by_cases ha : a = 0
  · rw [simple_toLp_eq_zero f (by linarith) ha, map_zero, map_zero, zero_apply,
      norm_zero, show lpNorm f (ENNReal.ofReal p) μ = 0 from ha, mul_zero, zero_mul]
  by_cases hb : b = 0
  · rw [simple_toLp_eq_zero g (div_pos (by linarith) (by linarith)) hb, map_zero,
      norm_zero, show lpNorm g (ENNReal.ofReal (p / (p - 1))) ν = 0 from hb, mul_zero]
  have ha' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
  have hb' : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
  let ca : ℂ := (a : ℂ)⁻¹
  let cb : ℂ := (b : ℂ)⁻¹
  have hca : ‖ca‖ = a⁻¹ := by simp [ca, Real.norm_eq_abs, abs_of_pos ha']
  have hcb : ‖cb‖ = b⁻¹ := by simp [cb, Real.norm_eq_abs, abs_of_pos hb']
  have hfa : lpNorm (ca • f) (ENNReal.ofReal p) μ ≤ 1 := by
    rw [SimpleFunc.coe_smul, lpNorm_const_smul]
    change ‖ca‖ * a ≤ 1
    rw [hca, inv_mul_cancel₀ ha]
  have hgb : lpNorm (cb • g) (ENNReal.ofReal (p / (p - 1))) ν ≤ 1 := by
    rw [SimpleFunc.coe_smul, lpNorm_const_smul]
    change ‖cb‖ * b ≤ 1
    rw [hcb, inv_mul_cancel₀ hb]
  have h := simple_pairing_unit T hM0 hM1 h0 h1 hp1 hp2 (ca • f) (cb • g) hfa hgb
  rw [simple_toLp_smul, simple_toLp_smul] at h
  simp only [map_smul, smul_apply, norm_smul, hca, hcb] at h
  have h' := mul_le_mul_of_nonneg_right h (mul_nonneg ha0 hb0)
  change _ ≤ _ * a * b
  convert h' using 1 <;> field_simp

private theorem simple_lpNorm
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {M0 M1 p : ℝ}
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ f : Lp ℂ 2 μ, lpNorm (T f) 1 ν ≤ M0 * lpNorm f 1 μ)
    (h1 : ‖T‖ ≤ M1) (hp1 : 1 < p) (hp2 : p < 2)
    (f : α →ₛ ℂ) :
    lpNorm (T ((f.memLp_of_isFiniteMeasure 2 μ).toLp f)) (ENNReal.ofReal p) ν ≤
      M0 ^ (2 / p - 1) * M1 ^ (2 - 2 / p) * lpNorm f (ENNReal.ofReal p) μ := by
  let q := p / (p - 1)
  have hp : 0 < p := by linarith
  have hhc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hhc.ennrealOfReal
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hhc.symm.lt.le⟩
  let H := T ((f.memLp_of_isFiniteMeasure 2 μ).toLp f)
  have hH : MemLp H (ENNReal.ofReal p) ν := (Lp.memLp H).mono_exponent
    (by exact_mod_cast hp2.le)
  let B := (ContinuousLinearMap.mul ℂ ℂ).lpPairing ν (ENNReal.ofReal p) (ENNReal.ofReal q)
  let C := M0 ^ (2 / p - 1) * M1 ^ (2 - 2 / p) * lpNorm f (ENNReal.ofReal p) μ
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg hM1 _))
    lpNorm_nonneg
  have hall (g : Lp ℂ (ENNReal.ofReal q) ν) : ‖B (hH.toLp H) g‖ ≤ C * ‖g‖ := by
    refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := ν) ENNReal.ofReal_ne_top).induction_on g
      (isClosed_le (B (hH.toLp H)).continuous.norm (continuous_const.mul continuous_norm)) ?_
    intro s
    let b := Lp.simpleFunc.toSimpleFunc s
    have hb : MemLp b 2 ν := b.memLp_of_isFiniteMeasure 2 ν
    have heq : B (hH.toLp H) (s : Lp ℂ (ENNReal.ofReal q) ν) =
        pairing H (hb.toLp b) := by
      rw [ContinuousLinearMap.lpPairing_eq_integral, pairing_eq]
      apply integral_congr_ae
      filter_upwards [hH.coeFn_toLp, hb.coeFn_toLp,
        Lp.simpleFunc.toSimpleFunc_eq_toFun s] with x hx hy hz
      simp only [ContinuousLinearMap.mul_apply', hx, hy]
      rw [hz]
    rw [heq]
    have hn : ‖(s : Lp ℂ (ENNReal.ofReal q) ν)‖ = lpNorm b (ENNReal.ofReal q) ν :=
      Lp.simpleFunc.norm_toSimpleFunc s
    rw [hn]
    exact simple_pairing T hM0 hM1 h0 h1 hp1 hp2 f b
  obtain ⟨g, hg, hgnorm, _, hpair⟩ := hH.exists_complex_norming_function hp1
  have heq : B (hH.toLp H) (hg.toLp g) = (lpNorm H (ENNReal.ofReal p) ν : ℂ) := by
    rw [ContinuousLinearMap.lpPairing_eq_integral, ← hpair]
    apply integral_congr_ae
    filter_upwards [hH.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp only [ContinuousLinearMap.mul_apply', hx, hy]
  have hbound := hall (hg.toLp g)
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg lpNorm_nonneg] at hbound
  exact hbound.trans (mul_le_of_le_one_right hC (by
    rw [Lp.norm_toLp, toReal_eLpNorm]
    exact hgnorm))

private def l2ToLp (p : ℝ) (hp : 0 < p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal p) μ := by
  have hpE : ENNReal.ofReal p ≤ 2 := by exact_mod_cast hp2
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) μ :=
    { toFun := fun f => ((Lp.memLp f).mono_exponent hpE).toLp f
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).mono_exponent hpE).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent hpE).toLp f)
            (((Lp.memLp g).mono_exponent hpE).toLp g),
          ((Lp.memLp f).mono_exponent hpE).coeFn_toLp,
          ((Lp.memLp g).mono_exponent hpE).coeFn_toLp] with x ha hb hc hd he
        simp only [ha, hb, hc, Pi.add_apply, hd, he]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).mono_exponent hpE).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hpE).toLp f),
          ((Lp.memLp f).mono_exponent hpE).coeFn_toLp] with x ha hb hc hd
        simp only [RingHom.id_apply, ha, hb, hc, Pi.smul_apply, hd] }
  refine L.mkContinuous (μ Set.univ ^ (1 / p - 1 / 2 : ℝ)).toReal ?_
  intro f
  change ‖((Lp.memLp f).mono_exponent hpE).toLp f‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpE (Lp.aestronglyMeasurable f)
  have hr : 0 ≤ 1 / p - 1 / 2 := sub_nonneg.mpr (one_div_le_one_div_of_le hp hp2)
  have ht : eLpNorm f 2 μ * μ Set.univ ^ (1 / p - 1 / 2 : ℝ) ≠ (⊤ : ℝ≥0∞) := by
    finiteness
  have he := ENNReal.toReal_mono ht (by
    simpa only [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofNat] using h)
  simpa only [ENNReal.toReal_mul, mul_comm] using he

private theorem norm_l2ToLp (p : ℝ) (hp : 0 < p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : Lp ℂ 2 μ) :
    ‖l2ToLp (μ := μ) p hp hp2 f‖ = lpNorm f (ENNReal.ofReal p) μ := by
  exact Lp.norm_toLp f ((Lp.memLp f).mono_exponent (by exact_mod_cast hp2))

end MeasureTheory.OneTwo

namespace ContinuousLinearMap
open MeasureTheory.OneTwo

/-- Sharp interpolation of the SAME complex L2 operator between its genuine L1
and L2 bounds on arbitrary finite measures. The input measure is not normalized.
The endpoint constants may vanish, and zero functions and zero measures are allowed. -/
theorem lpNorm_le_interpolation_one_two
    {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {M0 M1 p : ℝ}
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ f : Lp ℂ 2 μ, lpNorm (T f) 1 ν ≤ M0 * lpNorm f 1 μ)
    (h1 : ‖T‖ ≤ M1) (hp1 : 1 < p) (hp2 : p < 2) (f : Lp ℂ 2 μ) :
    lpNorm (T f) (ENNReal.ofReal p) ν ≤
      M0 ^ (2 / p - 1) * M1 ^ (2 - 2 / p) * lpNorm f (ENNReal.ofReal p) μ := by
  have hp : 0 < p := by linarith
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  have hc (ρ : Measure α) [IsFiniteMeasure ρ] :
      Continuous (fun g : Lp ℂ 2 ρ => lpNorm g (ENNReal.ofReal p) ρ) := by
    simpa only [norm_l2ToLp] using (l2ToLp (μ := ρ) p hp hp2.le).continuous.norm
  have hd : Continuous (fun g : Lp ℂ 2 ν => lpNorm g (ENNReal.ofReal p) ν) := by
    simpa only [norm_l2ToLp] using (l2ToLp (μ := ν) p hp hp2.le).continuous.norm
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := μ) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on f
    (isClosed_le (hd.comp T.continuous) (continuous_const.mul (hc μ))) ?_
  intro s
  let a := Lp.simpleFunc.toSimpleFunc s
  have ha : (a.memLp_of_isFiniteMeasure 2 μ).toLp a = (s : Lp ℂ 2 μ) := by
    exact congrArg Subtype.val (Lp.simpleFunc.toLp_toSimpleFunc s)
  rw [← ha]
  have hn : lpNorm ((a.memLp_of_isFiniteMeasure 2 μ).toLp a) (ENNReal.ofReal p) μ =
      lpNorm a (ENNReal.ofReal p) μ := by
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (MemLp.coeFn_toLp _))
  rw [hn]
  exact simple_lpNorm T hM0 hM1 h0 h1 hp1 hp2 a

/-- Closed-interval version, including the actual L1 and L2 endpoints. -/
theorem lpNorm_le_interpolation_one_two_of_mem_Icc
    {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {M0 M1 p : ℝ}
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (h0 : ∀ f : Lp ℂ 2 μ, lpNorm (T f) 1 ν ≤ M0 * lpNorm f 1 μ)
    (h1 : ‖T‖ ≤ M1) (hp : p ∈ Set.Icc (1 : ℝ) 2) (f : Lp ℂ 2 μ) :
    lpNorm (T f) (ENNReal.ofReal p) ν ≤
      M0 ^ (2 / p - 1) * M1 ^ (2 - 2 / p) * lpNorm f (ENNReal.ofReal p) μ := by
  rcases hp.1.eq_or_lt with h | hp1
  · subst p
    simpa only [ENNReal.ofReal_one, div_one, show (2 : ℝ) - 1 = 1 by norm_num,
      sub_self, Real.rpow_one, Real.rpow_zero, mul_one] using h0 f
  rcases hp.2.eq_or_lt with h | hp2
  · subst p
    have h := (T.le_opNorm f).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg f))
    simpa only [Lp.norm_def, toReal_eLpNorm, div_self (by norm_num : (2 : ℝ) ≠ 0),
      sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, ENNReal.ofReal_ofNat] using h
  exact lpNorm_le_interpolation_one_two T hM0 hM1 h0 h1 hp1 hp2 f

end ContinuousLinearMap
