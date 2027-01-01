/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Topology.Manifold.SublevelCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.TimeIntegral
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairingFamily

/-!
# Exponential absorption at a removable noncompact end

The logarithmic scalar barrier and cubic initial-tail estimates feed the localized
moving-volume energy argument. The public theorem retains the actual metric,
physical measure, exhaustion energy and native Levi-Civita Laplacian.
-/

set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Analysis.Parabolic

private lemma absorption_K_pos {a b K : ℝ} (hab : a < b)
    (hK : Real.exp 1 * (b - a) ≤ K) : 0 < K :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr hab)) hK

private lemma absorption_barrier_ge_one {a b K t : ℝ} (hab : a < b)
    (hK : Real.exp 1 * (b - a) ≤ K) (ht : t ∈ Ioc a b) :
    1 ≤ Real.log (K / (t-a)) := by
  have hp := absorption_K_pos hab hK
  apply (Real.le_log_iff_exp_le (div_pos hp (sub_pos.mpr ht.1))).mpr
  apply (le_div_iff₀ (sub_pos.mpr ht.1)).mpr
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
    (Real.exp_pos 1).le).trans hK

private lemma absorption_cubic_tail {q F : ℝ} (hq : 0 ≤ q) (hF : 0 < F) :
    (max (q-F) 0) ^ 2 ≤ q ^ 3 / F := by
  apply (le_div_iff₀ hF).mpr
  by_cases h : q ≤ F
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  · have hqF : F < q := lt_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr hqF.le)]
    have hsq : (q-F)^2 ≤ q^2 := by nlinarith [sq_nonneg F]
    calc
      (q-F)^2 * F ≤ q^2 * F := mul_le_mul_of_nonneg_right hsq hF.le
      _ ≤ q^2 * q := mul_le_mul_of_nonneg_left hqF.le (sq_nonneg q)
      _ = q^3 := by ring


private def absorptionSmoothPositive (ε x : ℝ) : ℝ :=
  x ^ 2 * expNegInvGlue (x / ε)

private def absorptionSmoothPositiveD (ε x : ℝ) : ℝ :=
  (2 * x + ε) * expNegInvGlue (x / ε)

private def absorptionSmoothPositiveDD (ε x : ℝ) : ℝ :=
  (2 + 2 * ε / x + ε ^ 2 / x ^ 2) * expNegInvGlue (x / ε)

private lemma absorption_glue_deriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun y => expNegInvGlue (y / ε))
      (ε / x ^ 2 * expNegInvGlue (x / ε)) x := by
  have hb : HasDerivAt expNegInvGlue
      ((x / ε)⁻¹ ^ 2 * expNegInvGlue (x / ε)) (x / ε) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) (x / ε)
  convert hb.comp x ((hasDerivAt_id x).div_const ε) using 1
  · rfl
  · by_cases hx : x = 0
    · simp [hx]
    · field_simp


private lemma absorption_smooth_positive_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (absorptionSmoothPositive ε) :=
  (contDiff_id.pow 2).mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const ε))

private lemma absorption_smooth_positiveD_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (absorptionSmoothPositiveD ε) :=
  ((contDiff_const.mul contDiff_id).add contDiff_const).mul
    (expNegInvGlue.contDiff.comp (contDiff_id.div_const ε))

private lemma absorption_smooth_positive_deriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (absorptionSmoothPositive ε) (absorptionSmoothPositiveD ε x) x := by
  convert ((hasDerivAt_id x).pow 2).mul (absorption_glue_deriv hε x) using 1
  · rfl
  · dsimp [absorptionSmoothPositiveD]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp


private lemma absorption_smooth_positiveD_deriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (absorptionSmoothPositiveD ε) (absorptionSmoothPositiveDD ε x) x := by
  convert (((hasDerivAt_id x).const_mul 2).add_const ε).mul
    (absorption_glue_deriv hε x) using 1
  · rfl
  · dsimp [absorptionSmoothPositiveDD]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
      ring

private lemma absorption_glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  by_cases hx : x ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos hx]
  · rw [expNegInvGlue, ite_eq_right hx]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge hx)))

private lemma absorption_smooth_positive_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ absorptionSmoothPositive ε x ∧
    absorptionSmoothPositive ε x ≤ (max x 0) ^ 2 ∧
    0 ≤ absorptionSmoothPositiveD ε x ∧
    0 ≤ absorptionSmoothPositiveDD ε x ∧
    absorptionSmoothPositiveD ε x ^ 2 ≤
      2 * absorptionSmoothPositive ε x * absorptionSmoothPositiveDD ε x := by
  have hE := expNegInvGlue.nonneg (x / ε)
  by_cases hx : x ≤ 0
  · have hz : expNegInvGlue (x / ε) = 0 :=
      expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hε.le)
    simp [absorptionSmoothPositive, absorptionSmoothPositiveD, absorptionSmoothPositiveDD, hz]
  · have hp : 0 < x := lt_of_not_ge hx
    have hsq : 2 * absorptionSmoothPositive ε x * absorptionSmoothPositiveDD ε x -
        absorptionSmoothPositiveD ε x ^ 2 = ε ^ 2 * expNegInvGlue (x / ε) ^ 2 := by
      dsimp [absorptionSmoothPositive, absorptionSmoothPositiveD, absorptionSmoothPositiveDD]
      field_simp
      ring
    refine ⟨mul_nonneg (sq_nonneg _) hE, ?_, ?_, ?_, ?_⟩
    · rw [max_eq_left hp.le]
      exact mul_le_of_le_one_right (sq_nonneg _) (absorption_glue_le_one _)
    · exact mul_nonneg (by positivity) hE
    · exact mul_nonneg (by positivity) hE
    · nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (expNegInvGlue (x / ε)))]

private lemma absorption_smooth_positive_limit (x : ℝ) :
    Tendsto (fun n : ℕ => absorptionSmoothPositive (1 / ((n : ℝ) + 1)) x)
      atTop (𝓝 ((max x 0) ^ 2)) := by
  have he (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  by_cases hx : x ≤ 0
  · have hz (n : ℕ) : absorptionSmoothPositive (1 / ((n : ℝ) + 1)) x = 0 := by
      unfold absorptionSmoothPositive
      rw [expNegInvGlue.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hx (he n).le), mul_zero]
    simpa only [hz, max_eq_right hx, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · have hp : 0 < x := lt_of_not_ge hx
    have ht : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1) / x)) atTop (𝓝 0) := by
      simpa only [zero_div, neg_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const x).neg
    have hlim := (Real.continuous_exp.tendsto 0).comp ht
    have hm := hlim.const_mul (x ^ 2)
    simpa only [Function.comp_def, absorptionSmoothPositive, expNegInvGlue,
      ite_eq_right (not_le.mpr (div_pos hp (he _))), inv_div, zero_div, neg_zero,
      Real.exp_zero, mul_one, max_eq_left hp.le] using hm


private lemma absorption_barrier_deriv {a K t : ℝ} (hK : 0 < K) (ht : a < t) :
    HasDerivAt (fun s => Real.log (K / (s - a))) (-(t - a)⁻¹) t := by
  have hd := ((hasDerivAt_const t K).div ((hasDerivAt_id t).sub_const a)
    (sub_ne_zero.mpr ht.ne')).log (div_ne_zero hK.ne' (sub_ne_zero.mpr ht.ne'))
  convert hd using 1
  · rfl
  · simp only [Pi.div_apply, id_eq]
    field_simp
    ring

private lemma absorption_barrier_supersolution {a b K C lam t : ℝ}
    (hab : a < b) (hC : 0 ≤ C) (hlam : 0 < lam)
    (hK : max (Real.exp 1 * (b - a)) ((1 + C * (b - a)) / lam) ≤ K)
    (ht : t ∈ Ioc a b) :
    C - lam * Real.exp (Real.log (K / (t - a))) ≤ -(t - a)⁻¹ := by
  have hp := absorption_K_pos hab ((le_max_left _ _).trans hK)
  have hbound := (div_le_iff₀ hlam).mp ((le_max_right _ _).trans hK)
  have htime : 0 < t - a := sub_pos.mpr ht.1
  rw [Real.exp_log (div_pos hp htime)]
  have hnum : C * (t - a) - lam * K ≤ -1 := by
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hC]
  calc
    C - lam * (K / (t - a)) = (C * (t - a) - lam * K) / (t - a) := by
      field_simp
    _ ≤ (-1 : ℝ) / (t - a) := div_le_div_of_nonneg_right hnum htime.le
    _ = -(t - a)⁻¹ := by ring

private lemma absorption_reaction_nonpositive {ε lam C q F qdot Fdot lap : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam)
    (hq : qdot - lap ≤ C - lam * Real.exp q)
    (hF : C - lam * Real.exp F ≤ Fdot) :
    absorptionSmoothPositiveD ε (q - F) * (qdot - Fdot - lap) ≤ 0 := by
  by_cases h : q ≤ F
  · unfold absorptionSmoothPositiveD
    rw [expNegInvGlue.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hε.le), mul_zero, zero_mul]
  · have hFq : Real.exp F ≤ Real.exp q := Real.exp_le_exp.mpr (le_of_not_ge h)
    have hneg : qdot - Fdot - lap ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hFq hlam.le]
    exact mul_nonpos_of_nonneg_of_nonpos
      (absorption_smooth_positive_bounds hε (q - F)).2.2.1 hneg


universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma absorption_inner_zero (g : SmoothRiemannianMetric I M)
    (x : M) (v : TangentSpace I x) : g.inner x 0 v = 0 := by
  exact congrArg (fun l : TangentSpace I x →L[ℝ] ℝ => l v) (map_zero (g.inner x))

omit [FiniteDimensional ℝ E] in
private lemma absorption_inner_nonneg (g : SmoothRiemannianMetric I M)
    (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp only [hv, map_zero, le_refl]
  · exact (g.pos x v hv).le

omit [FiniteDimensional ℝ E] in
private lemma absorption_metric_young (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) {f p q c : ℝ}
    (hf : 0 ≤ f) (hq : 0 ≤ q) (hdis : p ^ 2 ≤ 2 * f * q) :
    -(c ^ 2 * q * g.inner x v v) - 2 * c * p * g.inner x v w ≤
      2 * f * g.inner x w w := by
  have hw := absorption_inner_nonneg g x w
  by_cases hz : q = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg p]
    simpa only [hz, hp, mul_zero, zero_mul, neg_zero, zero_sub] using
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hf) hw
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hpos := absorption_inner_nonneg g x ((c * q) • v + p • w)
    have hsym := g.symm x w v
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul] at hpos
    rw [hsym] at hpos
    have hd := mul_le_mul_of_nonneg_right hdis hw
    nlinarith

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry.Integral.DivergenceTheorem

private lemma absorption_compact_test_ibp (g : SmoothRiemannianMetric I M)
    (f q : C^∞⟮I, M; ℝ⟯) (hf : HasCompactSupport f) :
    (∫ x, f x * ΔG g q x ∂riemannianVolumeMeasure I M g) =
      -(∫ x, g.inner x (gradFun g f x) (gradFun g q x)
        ∂riemannianVolumeMeasure I M g) := by
  let X := gradG g q
  let Y := smoothSmul (I := I) f f.contMDiff X
  have hY : HasCompactSupport Y := by
    change HasCompactSupport ((f : M → ℝ) • (X : (x : M) → TangentSpace I x))
    exact hf.smul_right
  have hz := integral_divergence_eq_zero_of_hasCompactSupport g Y hY
  have hpoint (x : M) : divergenceG g Y x =
      f x * ΔG g q x + g.inner x (gradFun g f x) (gradFun g q x) := by
    rw [divergence_g_smoothSmul g f f.contMDiff X x,
      tangentSectionAction_eq_inner_grad_g g f X x]
    change f x * ΔG g q x + g.inner x (gradFun g q x) (gradFun g f x) = _
    rw [g.symm x (gradFun g q x) (gradFun g f x)]
  have hfi : Integrable (fun x => f x * ΔG g q x) (riemannianVolumeMeasure I M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (f.contMDiff.continuous.mul (Δ_g_contMDiff g q).continuous) hf.mul_right
  have hgi : Integrable (fun x => g.inner x (gradFun g f x) (gradFun g q x))
      (riemannianVolumeMeasure I M g) := by
    have hc := TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g f) (gradG g q)
    have hs : HasCompactSupport (fun x => g.inner x (gradFun g f x) (gradFun g q x)) := by
      apply HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_grad_g g f hf)
      intro x hx
      apply subset_tsupport (gradG g f)
      intro hg
      exact hx ((congrArg (fun v : TangentSpace I x => g.inner x v ((gradG g q) x)) hg).trans
        (by exact absorption_inner_zero g x _))
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc hs
  simp_rw [hpoint] at hz
  rw [integral_add hfi hgi] at hz
  linarith


private lemma absorption_inner_integrable (g : SmoothRiemannianMetric I M)
    (f q : C^∞⟮I, M; ℝ⟯) (hf : HasCompactSupport f) :
    Integrable (fun x => g.inner x (gradFun g f x) (gradFun g q x))
      (riemannianVolumeMeasure I M g) := by
  have hc := TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g f) (gradG g q)
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc
  apply HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_grad_g g f hf)
  intro x hx
  apply subset_tsupport (gradG g f)
  intro hg
  exact hx ((congrArg (fun v : TangentSpace I x => g.inner x v ((gradG g q) x)) hg).trans
      (by exact absorption_inner_zero g x _))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_test_gradient (g : SmoothRiemannianMetric I M)
    (χ q : C^∞⟮I, M; ℝ⟯) {ε : ℝ} (hε : 0 < ε) (F : ℝ) (x : M) :
    gradFun g (fun y => χ y ^ 2 * absorptionSmoothPositiveD ε (q y - F)) x =
      (χ x ^ 2 * absorptionSmoothPositiveDD ε (q x - F)) • gradFun g q x +
        (2 * χ x * absorptionSmoothPositiveD ε (q x - F)) • gradFun g χ x := by
  have hpow : HasDerivAt (fun z : ℝ => z ^ 2) (2 * χ x) (χ x) := by
    simpa using! (hasDerivAt_id (χ x)).pow 2
  have hD : HasDerivAt (fun z => absorptionSmoothPositiveD ε (z - F))
      (absorptionSmoothPositiveDD ε (q x - F)) (q x) := by
    simpa using! (absorption_smooth_positiveD_deriv hε (q x - F)).comp (q x)
      ((hasDerivAt_id (q x)).sub_const F)
  have hDs : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y => absorptionSmoothPositiveD ε (q y - F)) :=
    (absorption_smooth_positiveD_smooth ε).contMDiff.comp (q.contMDiff.sub contMDiff_const)
  change gradientFun g (fun y => χ y ^ 2 * absorptionSmoothPositiveD ε (q y - F)) x = _
  rw [gradientFun_mul g ((χ.contMDiff.pow 2).mdifferentiable (by simp) x)
    (hDs.mdifferentiable (by simp) x)]
  rw [gradientFun_comp g hD.differentiableAt (q.contMDiff.mdifferentiable (by simp) x),
    gradientFun_comp g hpow.differentiableAt (χ.contMDiff.mdifferentiable (by simp) x),
    hD.deriv, hpow.deriv, smul_smul, smul_smul]
  congr 1
  congr 1
  ring

private lemma absorption_weighted_gradient_integrable (g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ)
    (v : M → ℝ) (hv : Continuous v) :
    Integrable (fun x => v x * g.inner x (gradFun g χ x) (gradFun g χ x))
      (riemannianVolumeMeasure I M g) := by
  have hi := TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g χ) (gradG g χ)
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g (hv.mul hi)
  apply HasCompactSupport.mul_left
  apply HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_grad_g g χ hχ)
  intro x hx
  apply subset_tsupport (gradG g χ)
  intro hg
  exact hx ((congrArg (fun v : TangentSpace I x => g.inner x v ((gradG g χ) x)) hg).trans
    (absorption_inner_zero g x _))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_compact_energy_pointwise (g : SmoothRiemannianMetric I M)
    (χ q : C^∞⟮I, M; ℝ⟯) {ε : ℝ} (hε : 0 < ε) (F : ℝ) (x : M) :
    -(g.inner x (gradFun g (fun y => χ y ^ 2 *
      absorptionSmoothPositiveD ε (q y - F)) x) (gradFun g q x)) ≤
      2 * (absorptionSmoothPositive ε (q x - F) *
        g.inner x (gradFun g χ x) (gradFun g χ x)) := by
  have hb := absorption_smooth_positive_bounds hε (q x - F)
  have hy := absorption_metric_young g x (gradFun g q x) (gradFun g χ x)
    (c := χ x) hb.1 hb.2.2.2.1 hb.2.2.2.2
  rw [absorption_test_gradient g χ q hε F x]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm x (gradFun g χ x) (gradFun g q x)]
  convert hy using 1 <;> ring

private lemma absorption_compact_energy (g : SmoothRiemannianMetric I M)
    (χ q : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ)
    {ε : ℝ} (hε : 0 < ε) (F : ℝ) :
    (∫ x, χ x ^ 2 * absorptionSmoothPositiveD ε (q x - F) * ΔG g q x
      ∂riemannianVolumeMeasure I M g) ≤
      2 * ∫ x, absorptionSmoothPositive ε (q x - F) *
        g.inner x (gradFun g χ x) (gradFun g χ x) ∂riemannianVolumeMeasure I M g := by
  let f : C^∞⟮I, M; ℝ⟯ := ⟨fun x => χ x ^ 2 * absorptionSmoothPositiveD ε (q x - F),
    (χ.contMDiff.pow 2).mul ((absorption_smooth_positiveD_smooth ε).contMDiff.comp
      (q.contMDiff.sub contMDiff_const))⟩
  have hsq : HasCompactSupport (fun x => χ x ^ 2) := by
    simpa only [pow_two] using!
      (hχ.mul_right : HasCompactSupport (fun x => χ x * χ x))
  have hf : HasCompactSupport f := hsq.mul_right
  have hgi := absorption_inner_integrable g f q hf
  have hci := absorption_weighted_gradient_integrable g χ hχ
    (fun x => absorptionSmoothPositive ε (q x - F))
    (((absorption_smooth_positive_smooth ε).contMDiff.comp
      (q.contMDiff.sub contMDiff_const)).continuous)
  change (∫ x, f x * ΔG g q x ∂riemannianVolumeMeasure I M g) ≤ _
  rw [absorption_compact_test_ibp g f q hf, ← integral_neg, ← integral_const_mul]
  apply integral_mono hgi.neg (hci.const_mul 2)
  exact fun x => absorption_compact_energy_pointwise g χ q hε F x

private abbrev AbsorptionMetricSmooth (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) :=
  ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) α p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_time_derivative {J : Set ℝ} (hJ : IsOpen J)
    {f : ℝ × M → ℝ} (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) (x : M) :
    HasDerivAt (fun s => f (s, x)) (deriv (fun s => f (s, x)) t) t := by
  have hat := hf.contMDiffAt (x := (t, x)) ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hl := hat.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contMDiffAt_iff_contDiffAt.mp hl).differentiableAt (by simp)).hasDerivAt

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_time_derivative_smooth {J : Set ℝ} (hJ : IsOpen J)
    {f : ℝ × M → ℝ} (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => deriv (fun s => f (s, x)) t) := by
  intro x
  have hat := hf.contMDiffAt (x := (t, x)) ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => f (s, p.2)) p.1) (t, x) :=
    DifferentialGeometry.timeDeriv_smoothAt hat (by simp)
  exact hd.comp x (contMDiffAt_const.prodMk contMDiffAt_id)

omit [I.Boundaryless] in
private lemma absorption_local_energy_derivative
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : AbsorptionMetricSmooth g J)
    (Q : ℝ → C^∞⟮I, M; ℝ⟯)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (J ×ˢ univ))
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ)
    {ε : ℝ} (hε : 0 < ε) (F : ℝ → ℝ)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F J)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt
      (fun s => ∫ x, χ x ^ 2 * absorptionSmoothPositive ε (Q s x - F s)
        ∂riemannianVolumeMeasure I M (g s))
      (∫ x, χ x ^ 2 * absorptionSmoothPositiveD ε (Q t x - F t) *
          (deriv (fun s => Q s x) t - deriv F t) +
        (1 / 2) * traceTimeDerivMetric (I := I) g t x *
          (χ x ^ 2 * absorptionSmoothPositive ε (Q t x - F t))
        ∂riemannianVolumeMeasure I M (g t)) t := by
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => χ p.2 ^ 2 * absorptionSmoothPositive ε (Q p.1 p.2 - F p.1))
      (J ×ˢ univ) := by
    refine ((χ.contMDiff.comp contMDiff_snd).pow 2).contMDiffOn.mul ?_
    exact (absorption_smooth_positive_smooth ε).contMDiff.comp_contMDiffOn
      (hQ.sub (hF.comp contMDiffOn_fst (fun _ hp => hp.1)))
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    g hJ hg (fun s x => χ x ^ 2 * absorptionSmoothPositive ε (Q s x - F s))
    (hf.of_le (by simp)) hχ (fun s hs x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; simp) ht
  have hFt : HasDerivAt F (deriv F t) t :=
    ((contMDiffAt_iff_contDiffAt.mp (hF.contMDiffAt (hJ.mem_nhds ht))).differentiableAt
      (by simp)).hasDerivAt
  have heq (x : M) :
      deriv (fun s => χ x ^ 2 * absorptionSmoothPositive ε (Q s x - F s)) t =
      χ x ^ 2 * absorptionSmoothPositiveD ε (Q t x - F t) *
        (deriv (fun s => Q s x) t - deriv F t) := by
    have h := ((absorption_smooth_positive_deriv hε (Q t x - F t)).comp t
      ((absorption_time_derivative hJ hQ ht x).sub hFt)).const_mul (χ x ^ 2)
    convert h.deriv using 1
    · rfl
    · ring
  simpa only [riemannianMeasureFamily_def, heq] using hd

omit [I.Boundaryless] in
private lemma absorption_local_energy_integrable
    (g : SmoothRiemannianMetric I M) (q χ : C^∞⟮I, M; ℝ⟯)
    (hχ : HasCompactSupport χ) (ε F : ℝ) :
    Integrable (fun x => χ x ^ 2 * absorptionSmoothPositive ε (q x - F))
      (riemannianVolumeMeasure I M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (((χ.contMDiff.pow 2).mul ((absorption_smooth_positive_smooth ε).contMDiff.comp
      (q.contMDiff.sub contMDiff_const))).continuous)
  have hsq : HasCompactSupport (fun x => χ x ^ 2) := by
    simpa only [pow_two] using!
      (hχ.mul_right : HasCompactSupport (fun x => χ x * χ x))
  exact hsq.mul_right

omit [I.Boundaryless] in
private lemma absorption_cutoff_integrable (g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) (v : M → ℝ) (hv : Continuous v) :
    Integrable (fun x => χ x ^ 2 * v x) (riemannianVolumeMeasure I M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((χ.contMDiff.continuous.pow 2).mul hv)
  have hsq : HasCompactSupport (fun x => χ x ^ 2) := by
    simpa only [pow_two] using!
      (hχ.mul_right : HasCompactSupport (fun x => χ x * χ x))
  exact hsq.mul_right

private lemma absorption_smooth_positive_le_square {ε q F : ℝ} (hε : 0 < ε)
    (hq : 0 ≤ q) (hF : 0 ≤ F) : absorptionSmoothPositive ε (q - F) ≤ q ^ 2 := by
  have hmax : max (q - F) 0 ≤ q := max_le (by linarith) hq
  have hs := absorption_smooth_positive_bounds hε (q - F)
  exact hs.2.1.trans (by nlinarith [le_max_right (q - F) 0])

private lemma absorption_local_energy_rate_bound
    (g : SmoothRiemannianMetric I M) (q χ : C^∞⟮I, M; ℝ⟯)
    (hχ : HasCompactSupport χ) {ε : ℝ} (hε : 0 < ε)
    (F Fdot B : ℝ) (qdot rate : M → ℝ)
    (hdt : Continuous qdot) (htr : Continuous rate)
    (hrate : ∀ x, rate x ≤ B)
    (hreaction : ∀ x, absorptionSmoothPositiveD ε (q x - F) *
      (qdot x - Fdot - ΔG g q x) ≤ 0)
    (hqpos : ∀ x, 0 ≤ q x) (hFpos : 0 ≤ F) :
    (∫ x, χ x ^ 2 * absorptionSmoothPositiveD ε (q x - F) *
          (qdot x - Fdot) +
        rate x *
          (χ x ^ 2 * absorptionSmoothPositive ε (q x - F))
        ∂riemannianVolumeMeasure I M g) ≤
      B * (∫ x, χ x ^ 2 * absorptionSmoothPositive ε (q x - F)
        ∂riemannianVolumeMeasure I M g) +
      2 * (∫ x, q x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x)
        ∂riemannianVolumeMeasure I M g) := by
  let ψ := fun x => absorptionSmoothPositive ε (q x - F)
  let Dψ := fun x => absorptionSmoothPositiveD ε (q x - F)
  have hψ : Continuous ψ :=
    ((absorption_smooth_positive_smooth ε).contMDiff.comp
      (q.contMDiff.sub contMDiff_const)).continuous
  have hD : Continuous Dψ :=
    ((absorption_smooth_positiveD_smooth ε).contMDiff.comp
      (q.contMDiff.sub contMDiff_const)).continuous
  have hi : Integrable (fun x => χ x ^ 2 * Dψ x *
        (qdot x - Fdot) +
      rate x * (χ x ^ 2 * ψ x))
      (riemannianVolumeMeasure I M g) := by
    convert absorption_cutoff_integrable g χ hχ
      (fun x => Dψ x * (qdot x - Fdot) +
        rate x * ψ x)
      ((hD.mul (hdt.sub continuous_const)).add
        (htr.mul hψ)) using 1
    ext x
    ring
  have hj : Integrable (fun x => χ x ^ 2 * Dψ x * ΔG g q x)
      (riemannianVolumeMeasure I M g) := by
    convert absorption_cutoff_integrable g χ hχ
      (fun x => Dψ x * ΔG g q x)
      (hD.mul (Δ_g_contMDiff g q).continuous) using 1
    ext x
    ring
  have hm := absorption_local_energy_integrable g q χ hχ ε (F)
  have hbound :
      (∫ x, χ x ^ 2 * Dψ x * (qdot x - Fdot) +
        rate x * (χ x ^ 2 * ψ x)
        ∂riemannianVolumeMeasure I M g) ≤
      (∫ x, χ x ^ 2 * Dψ x * ΔG g q x
        ∂riemannianVolumeMeasure I M g) +
      B * (∫ x, χ x ^ 2 * ψ x ∂riemannianVolumeMeasure I M g) := by
    rw [← integral_const_mul, ← integral_add hj (hm.const_mul B)]
    apply integral_mono hi (hj.add (hm.const_mul B))
    intro x
    have hr := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (χ x)) (hreaction x)
    have hv := mul_le_mul_of_nonneg_right (hrate x)
      (mul_nonneg (sq_nonneg (χ x)) (absorption_smooth_positive_bounds hε (q x - F)).1)
    dsimp only [Dψ, ψ, Pi.add_apply]
    nlinarith
  have hc := absorption_compact_energy g χ q hχ hε (F)
  have hw := absorption_weighted_gradient_integrable g χ hχ ψ hψ
  have hwq := absorption_weighted_gradient_integrable g χ hχ
    (fun x => q x ^ 2) (q.contMDiff.continuous.pow 2)
  have hcmp : (∫ x, ψ x * g.inner x (gradFun g χ x) (gradFun g χ x)
      ∂riemannianVolumeMeasure I M g) ≤
      ∫ x, q x ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x)
        ∂riemannianVolumeMeasure I M g := by
    apply integral_mono hw hwq
    intro x
    exact mul_le_mul_of_nonneg_right
      (absorption_smooth_positive_le_square hε (hqpos x) hFpos)
      (absorption_inner_nonneg g x _)
  change _ ≤ B * (∫ x, χ x ^ 2 * ψ x ∂riemannianVolumeMeasure I M g) + _
  change _ ≤ _ at hbound
  linarith

private lemma absorption_integrating_factor {s t B : ℝ} (hst : s ≤ t)
    {e f : ℝ → ℝ} (hes : 0 ≤ e s) (hf : IntegrableOn f (Icc s t))
    (hfpos : ∀ x ∈ Icc s t, 0 ≤ f x)
    (he : ∀ x ∈ Icc s t, ∃ d, HasDerivAt e d x ∧ d ≤ B * e x + f x) :
    e t ≤ Real.exp (|B| * (t - s)) * (e s + ∫ x in s..t, f x) := by
  let w := fun x => Real.exp (B * (t - x)) * e x
  let C := Real.exp (|B| * (t - s))
  have hexp (x : ℝ) : HasDerivAt (fun y => Real.exp (B * (t - y)))
      (-B * Real.exp (B * (t - x))) x := by
    convert ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul B |>.exp using 1
    · rfl
    · simp only [Pi.sub_apply, id_eq]
      ring
  have hde (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt e (deriv e x) x := by
    obtain ⟨d, hd, _⟩ := he x hx
    simpa only [hd.deriv] using hd
  have hle (x : ℝ) (hx : x ∈ Icc s t) : deriv e x ≤ B * e x + f x := by
    obtain ⟨d, hd, hb⟩ := he x hx
    simpa only [hd.deriv] using hb
  have hdw (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt w
      (Real.exp (B * (t - x)) * (deriv e x - B * e x)) x := by
    convert (hexp x).mul (hde x hx) using 1
    ring
  have hw : ContinuousOn w (Icc s t) := fun x hx => (hdw x hx).continuousAt.continuousWithinAt
  have hC (x : ℝ) (hx : x ∈ Icc s t) : Real.exp (B * (t - x)) ≤ C := by
    apply Real.exp_le_exp.mpr
    calc
      B * (t - x) ≤ |B| * (t - x) :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (sub_nonneg.mpr hx.2)
      _ ≤ |B| * (t - s) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 t) (abs_nonneg B)
  have hbound := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    hst hw (fun x hx => (hdw x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt)
    (hf.const_mul C) (fun x hx => show
      Real.exp (B * (t - x)) * (deriv e x - B * e x) ≤ C * f x from
      (mul_le_mul_of_nonneg_left (by linarith [hle x ⟨hx.1.le, hx.2.le⟩])
        (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (hC x ⟨hx.1.le, hx.2.le⟩)
          (hfpos x ⟨hx.1.le, hx.2.le⟩)))
  have hinit := mul_le_mul_of_nonneg_right (hC s ⟨le_rfl, hst⟩) hes
  simp only [w, sub_self, mul_zero, Real.exp_zero, one_mul,
    intervalIntegral.integral_const_mul] at hbound
  change e t ≤ C * (e s + ∫ x in s..t, f x)
  nlinarith

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_half_trace_continuous
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : AbsorptionMetricSmooth g J) {t : ℝ} (ht : t ∈ J) :
    Continuous (fun x : M => (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g t x) := by
  have hc : ContinuousOn (fun p : ℝ × M => traceTimeDerivMetric (I := I) g p.1 p.2)
      (J ×ˢ (univ : Set M)) :=
    continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn (I := I) (M := M) hJ hg
  apply Continuous.const_mul
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp := hc.continuousAt (x := (t, x))
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  exact hp.comp (continuousAt_const.prodMk continuousAt_id)

private lemma absorption_local_energy_estimate
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : AbsorptionMetricSmooth g J) (Q : ℝ → C^∞⟮I, M; ℝ⟯)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (J ×ˢ univ))
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ)
    {ε : ℝ} (hε : 0 < ε) (F : ℝ → ℝ)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F J)
    {s t B : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ J)
    (hrate : ∀ r ∈ Icc s t, ∀ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g r x ≤ B)
    (hreaction : ∀ r ∈ Icc s t, ∀ x, absorptionSmoothPositiveD ε (Q r x - F r) *
      (deriv (fun v => Q v x) r - deriv F r - ΔG (g r) (Q r) x) ≤ 0)
    (hqpos : ∀ r ∈ Icc s t, ∀ x, 0 ≤ Q r x)
    (hFpos : ∀ r ∈ Icc s t, 0 ≤ F r)
    (hi : IntegrableOn (fun r => ∫ x, Q r x ^ 2 *
      (g r).inner x (gradFun (g r) χ x) (gradFun (g r) χ x)
      ∂riemannianVolumeMeasure I M (g r)) (Icc s t)) :
    (∫ x, χ x ^ 2 * absorptionSmoothPositive ε (Q t x - F t)
      ∂riemannianVolumeMeasure I M (g t)) ≤
    Real.exp (|B| * (t - s)) *
      ((∫ x, χ x ^ 2 * absorptionSmoothPositive ε (Q s x - F s)
        ∂riemannianVolumeMeasure I M (g s)) +
        2 * ∫ r in s..t, ∫ x, Q r x ^ 2 *
          (g r).inner x (gradFun (g r) χ x) (gradFun (g r) χ x)
          ∂riemannianVolumeMeasure I M (g r)) := by
  have he : ∀ r ∈ Icc s t, ∃ d,
      HasDerivAt (fun v => ∫ x, χ x ^ 2 * absorptionSmoothPositive ε (Q v x - F v)
        ∂riemannianVolumeMeasure I M (g v)) d r ∧
      d ≤ B * (∫ x, χ x ^ 2 * absorptionSmoothPositive ε (Q r x - F r)
        ∂riemannianVolumeMeasure I M (g r)) +
        2 * (∫ x, Q r x ^ 2 * (g r).inner x (gradFun (g r) χ x) (gradFun (g r) χ x)
          ∂riemannianVolumeMeasure I M (g r)) := by
    intro r hr
    refine ⟨_, absorption_local_energy_derivative g hJ hg Q hQ χ hχ hε F hF (hsub hr), ?_⟩
    exact absorption_local_energy_rate_bound (g r) (Q r) χ hχ hε (F r) (deriv F r) B
      (fun x => deriv (fun v => Q v x) r)
      (fun x => (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g r x)
      (absorption_time_derivative_smooth hJ hQ (hsub hr)).continuous
      (absorption_half_trace_continuous g hJ hg (hsub hr))
      (hrate r hr) (hreaction r hr) (hqpos r hr) (hFpos r hr)
  have hnonneg (r : ℝ) : 0 ≤ ∫ x, χ x ^ 2 * absorptionSmoothPositive ε (Q r x - F r)
      ∂riemannianVolumeMeasure I M (g r) :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (absorption_smooth_positive_bounds hε _).1)
  have herr (r : ℝ) : 0 ≤ 2 * ∫ x, Q r x ^ 2 *
      (g r).inner x (gradFun (g r) χ x) (gradFun (g r) χ x)
      ∂riemannianVolumeMeasure I M (g r) := by
    apply mul_nonneg (by norm_num)
    exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (absorption_inner_nonneg (g r) x _))
  simpa only [intervalIntegral.integral_const_mul] using
    absorption_integrating_factor hst (hnonneg s) (hi.const_mul 2) (fun r _ => herr r) he

omit [I.Boundaryless] in
private lemma absorption_regularized_integral_limit (g : SmoothRiemannianMetric I M)
    (q χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) {F : ℝ}
    (hq : ∀ x, 0 ≤ q x) (hF : 0 ≤ F) :
    Tendsto (fun n : ℕ => ∫ x, χ x ^ 2 *
      absorptionSmoothPositive (1 / ((n : ℝ) + 1)) (q x - F)
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, χ x ^ 2 * (max (q x - F) 0) ^ 2 ∂riemannianVolumeMeasure I M g)) := by
  have he (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  apply tendsto_integral_of_dominated_convergence (fun x => χ x ^ 2 * q x ^ 2)
  · intro n
    exact (absorption_local_energy_integrable g q χ hχ _ F).aestronglyMeasurable
  · exact absorption_cutoff_integrable g χ hχ _ ((q.contMDiff.continuous).pow 2)
  · intro n
    filter_upwards [] with x
    have hpos := mul_nonneg (sq_nonneg (χ x)) (absorption_smooth_positive_bounds (he n) (q x - F)).1
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left
      (absorption_smooth_positive_le_square (he n) (hq x) hF) (sq_nonneg _)
  · filter_upwards [] with x
    exact (absorption_smooth_positive_limit (q x - F)).const_mul (χ x ^ 2)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_sublevel_gradient (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (R : ℝ) (x : M) :
    gradFun g (DifferentialGeometry.Analysis.sublevelCutoff ρ R) x =
      (deriv DifferentialGeometry.Analysis.CutoffProfile.value (ρ x / R) / R) •
        gradFun g ρ x := by
  let φ : ℝ → ℝ := fun s => DifferentialGeometry.Analysis.CutoffProfile.value (s / R)
  have hφ : HasDerivAt φ
      (deriv DifferentialGeometry.Analysis.CutoffProfile.value (ρ x / R) / R) (ρ x) := by
    simpa only [φ, Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using!
      ((DifferentialGeometry.Analysis.CutoffProfile.contDiff.differentiable (by simp)
        (ρ x / R)).hasDerivAt.comp (ρ x) ((hasDerivAt_id (ρ x)).div_const R))
  change gradFun g (fun y => φ (ρ y)) x = _
  rw [gradFun_comp g hφ.differentiableAt (ρ.contMDiff.mdifferentiable (by simp) x), hφ.deriv]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_cutoff_error_bound (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) {R A q : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (x : M) (hq : 0 ≤ q) (hbound : q ≤ A * ρ x) :
    q ^ 2 * g.inner x (gradFun g (DifferentialGeometry.Analysis.sublevelCutoff ρ R) x)
      (gradFun g (DifferentialGeometry.Analysis.sublevelCutoff ρ R) x) ≤
      (2 * A * DifferentialGeometry.Analysis.CutoffProfile.derivBound) ^ 2 *
        g.inner x (gradFun g ρ x) (gradFun g ρ x) := by
  let d := deriv DifferentialGeometry.Analysis.CutoffProfile.value (ρ x / R)
  let D := DifferentialGeometry.Analysis.CutoffProfile.derivBound
  have hD : 0 ≤ D := DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
  have hd : |d| ≤ D := DifferentialGeometry.Analysis.CutoffProfile.abs_deriv_le_derivBound _
  have hc : |q * d / R| ≤ 2 * A * D := by
    by_cases hx : 2 * R ≤ ρ x
    · have hd0 : d = 0 := DifferentialGeometry.Analysis.CutoffProfile.deriv_zero_of_ge
        ((le_div_iff₀ hR).mpr hx)
      rw [hd0, mul_zero, zero_div, abs_zero]
      positivity
    · have hqR : q / R ≤ 2 * A := (div_le_iff₀ hR).mpr (by
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) hA])
      calc
        |q * d / R| = (q / R) * |d| := by
          rw [abs_div, abs_mul, abs_of_nonneg hq, abs_of_pos hR]
          ring
        _ ≤ (q / R) * D := mul_le_mul_of_nonneg_left hd (div_nonneg hq hR.le)
        _ ≤ 2 * A * D := mul_le_mul_of_nonneg_right hqR hD
  have hs : (q * d / R) ^ 2 ≤ (2 * A * D) ^ 2 := by
    nlinarith [sq_abs (q * d / R), abs_nonneg (q * d / R)]
  have he := mul_le_mul_of_nonneg_right hs (absorption_inner_nonneg g x (gradFun g ρ x))
  rw [absorption_sublevel_gradient g ρ R x]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change q ^ 2 * (d / R * (d / R * _)) ≤ (2 * A * D) ^ 2 * _
  convert he using 1
  ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_cutoff_gradient_eventually_zero (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (x : M) :
    ∀ᶠ n : ℕ in atTop,
      gradFun g (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x = 0 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (ρ x))] with n hn
  rw [absorption_sublevel_gradient g ρ ((n : ℝ) + 1) x,
    DifferentialGeometry.Analysis.CutoffProfile.deriv_zero_of_le
      ((div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr hn), zero_div, zero_smul]

omit [I.Boundaryless] in
private lemma absorption_lintegral_density (q h : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (riemannianVolumeDensity q h x * f x)
      ∂riemannianVolumeMeasure I M q) =
    ∫⁻ x, ENNReal.ofReal (f x) ∂riemannianVolumeMeasure I M h := by
  rw [riemannianVolumeMeasure_eq_withDensity q h,
    lintegral_withDensity_eq_lintegral_mul (μ := riemannianVolumeMeasure I M q)
      (f := fun x => ENNReal.ofReal (riemannianVolumeDensity q h x))
      (g := fun x => ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff q h).continuous.measurable)
      (ENNReal.measurable_ofReal.comp hf)]
  apply lintegral_congr
  intro x
  exact ENNReal.ofReal_mul (riemannianVolumeDensity_pos q h x).le

private lemma absorption_spacetime_cutoff_error
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun z : ℝ × M => chartGramMatrix (g z.1) α z.2 i j)
        (univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (Q : ℝ → C^∞⟮I, M; ℝ⟯) (hQ : Continuous (fun z : ℝ × M => Q z.1 z.2))
    (ρ : C^∞⟮I, M; ℝ⟯) {a b A : ℝ} (hA : 0 ≤ A)
    (hQbound : ∀ t ∈ Icc a b, ∀ x, 0 ≤ Q t x ∧ Q t x ≤ A * ρ x)
    (he : (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal
      ((g t).inner x (gradFun (g t) ρ x) (gradFun (g t) ρ x))
      ∂riemannianVolumeMeasure I M (g t)) < ⊤) :
    (∀ n : ℕ, IntegrableOn (fun t => ∫ x, Q t x ^ 2 *
      (g t).inner x
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
      ∂riemannianVolumeMeasure I M (g t)) (Icc a b)) ∧
    Tendsto (fun n : ℕ => ∫ t in Icc a b, ∫ x, Q t x ^ 2 *
      (g t).inner x
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
      ∂riemannianVolumeMeasure I M (g t)) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M (g a)
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite (g a)
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let d : ℝ × M → ℝ := fun z => riemannianVolumeDensity (g a) (g z.1) z.2
  let e : ℝ × M → ℝ := fun z =>
    (g z.1).inner z.2 (gradFun (g z.1) ρ z.2) (gradFun (g z.1) ρ z.2)
  let χ (n : ℕ) := DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)
  let f (n : ℕ) : ℝ × M → ℝ := fun z => Q z.1 z.2 ^ 2 *
    (g z.1).inner z.2 (gradFun (g z.1) (χ n) z.2) (gradFun (g z.1) (χ n) z.2)
  let C := (2 * A * DifferentialGeometry.Analysis.CutoffProfile.derivBound) ^ 2
  have hd : Continuous d := by
    simpa only [univ_prod_univ, continuousOn_univ] using
      riemannianVolumeDensity_family_continuousOn (g a) g hg
  have hme (v : C^∞⟮I, M; ℝ⟯) : Measurable (fun z : ℝ × M =>
      (g z.1).inner z.2 (gradFun (g z.1) v z.2) (gradFun (g z.1) v z.2)) := by
    exact measurable_inner_gradientFun_family g (fun _ => v) (fun _ => v)
      (v.contMDiff.continuous.comp continuous_snd) (v.contMDiff.continuous.comp continuous_snd)
      hg
  have hem : Measurable e := hme ρ
  have hfm (n : ℕ) : Measurable (f n) := (hQ.measurable.pow_const 2).mul (hme (χ n))
  have hdpos (z : ℝ × M) : 0 ≤ d z := (riemannianVolumeDensity_pos (g a) (g z.1) z.2).le
  have hepos (z : ℝ × M) : 0 ≤ e z := absorption_inner_nonneg (g z.1) z.2 _
  have hfpos (n : ℕ) (z : ℝ × M) : 0 ≤ f n z :=
    mul_nonneg (sq_nonneg _) (absorption_inner_nonneg (g z.1) z.2 _)
  have hi : Integrable (fun z => d z * e z) (ν.prod μ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hd.measurable.mul hem).aestronglyMeasurable
      (Eventually.of_forall fun z => mul_nonneg (hdpos z) (hepos z))).mp
    change (∫⁻ z, ENNReal.ofReal (d z * e z) ∂ν.prod μ) ≠ (⊤ : ℝ≥0∞)
    rw [lintegral_prod (μ := ν) (ν := μ) (fun z => ENNReal.ofReal (d z * e z))
      (ENNReal.measurable_ofReal.comp (hd.measurable.mul hem)).aemeasurable]
    have heq : (∫⁻ t, ∫⁻ x, ENNReal.ofReal (d (t, x) * e (t, x)) ∂μ ∂ν) =
        ∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal (e (t, x))
          ∂riemannianVolumeMeasure I M (g t) := by
      apply lintegral_congr
      intro t
      exact absorption_lintegral_density (g a) (g t) _
        (hem.comp (measurable_const.prodMk measurable_id))
    rw [heq]
    exact he.ne
  have hat : ∀ᵐ z ∂ν.prod μ, z.1 ∈ Icc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Eventually.of_forall fun _ => ht
  have hbound (n : ℕ) : ∀ᵐ z ∂ν.prod μ, ‖d z * f n z‖ ≤ C * (d z * e z) := by
    filter_upwards [hat] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hdpos z) (hfpos n z))]
    have hb := absorption_cutoff_error_bound (g z.1) ρ (R := (n : ℝ) + 1)
      (by positivity) hA z.2 (hQbound z.1 hz z.2).1 (hQbound z.1 hz z.2).2
    calc
      d z * f n z ≤ d z * (C * e z) := mul_le_mul_of_nonneg_left hb (hdpos z)
      _ = C * (d z * e z) := by ring
  have hfi (n : ℕ) : Integrable (fun z => d z * f n z) (ν.prod μ) :=
    (hi.const_mul C).mono' (hd.measurable.mul (hfm n)).aestronglyMeasurable (hbound n)
  have heq (n : ℕ) (t : ℝ) : (∫ x, d (t, x) * f n (t, x) ∂μ) =
      ∫ x, f n (t, x) ∂riemannianVolumeMeasure I M (g t) := by
    simpa only [smul_eq_mul] using
      (integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g a) (g t)
        (fun x => f n (t, x))).symm
  constructor
  · intro n
    simpa only [heq n, f, χ, ν] using! (hfi n).integral_prod_left
  · have ht : Tendsto (fun n : ℕ => ∫ z, d z * f n z ∂ν.prod μ) atTop
        (𝓝 (∫ z : ℝ × M, (0 : ℝ) ∂ν.prod μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun z => C * (d z * e z))
      · intro n
        exact (hd.measurable.mul (hfm n)).aestronglyMeasurable
      · exact hi.const_mul C
      · exact hbound
      · filter_upwards [] with z
        apply tendsto_const_nhds.congr'
        filter_upwards [absorption_cutoff_gradient_eventually_zero (g z.1) ρ z.2] with n hn
        simp only [f, χ, hn, absorption_inner_zero, mul_zero]
    simpa only [integral_zero, integral_prod _ (hfi _), heq] using ht

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M] in
private lemma absorption_clamp_continuousOn {f : ℝ × M → ℝ} {J : Set ℝ} {S : Set M}
    (hf : ContinuousOn f (J ×ˢ S)) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) :
    ContinuousOn (fun z : ℝ × M => f (min (max z.1 a) b, z.2)) (univ ×ˢ S) := by
  have hc : Continuous (fun z : ℝ × M => (min (max z.1 a) b, z.2)) :=
    ((continuous_fst.max continuous_const).min continuous_const).prodMk continuous_snd
  exact hf.comp hc.continuousOn
    (fun z hz => ⟨hsub ⟨le_min (le_max_right z.1 a) hab, min_le_right _ _⟩, hz.2⟩)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma absorption_clamped_gram
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun z : ℝ × M => chartGramMatrix (g z.1) α z.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) :
    ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun z : ℝ × M => chartGramMatrix (g (min (max z.1 a) b)) α z.2 i j)
        (univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  intro α i j
  exact absorption_clamp_continuousOn (hg α i j) hab hsub

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma absorption_clamped_quantity
    (Q : ℝ → C^∞⟮I, M; ℝ⟯) {J : Set ℝ}
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Q z.1 z.2) (J ×ˢ univ))
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) :
    Continuous (fun z : ℝ × M => Q (min (max z.1 a) b) z.2) := by
  have hc : Continuous (fun t : ℝ => min (max t a) b) :=
    (continuous_id.max continuous_const).min continuous_const
  exact hQ.continuousOn.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨hsub ⟨le_min (le_max_right z.1 a) hab, min_le_right _ _⟩, mem_univ z.2⟩)

private lemma absorption_slab_cutoff_error
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : AbsorptionMetricSmooth g J)
    (Q : ℝ → C^∞⟮I, M; ℝ⟯)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Q z.1 z.2) (J ×ˢ univ))
    (ρ : C^∞⟮I, M; ℝ⟯) {a b A : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) (hA : 0 ≤ A)
    (hQbound : ∀ t ∈ Icc a b, ∀ x, 0 ≤ Q t x ∧ Q t x ≤ A * ρ x)
    (he : (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal
      ((g t).inner x (gradFun (g t) ρ x) (gradFun (g t) ρ x))
      ∂riemannianVolumeMeasure I M (g t)) < ⊤) :
    (∀ n : ℕ, IntegrableOn (fun t => ∫ x, Q t x ^ 2 *
      (g t).inner x
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
      ∂riemannianVolumeMeasure I M (g t)) (Icc a b)) ∧
    Tendsto (fun n : ℕ => ∫ t in Icc a b, ∫ x, Q t x ^ 2 *
      (g t).inner x
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
      ∂riemannianVolumeMeasure I M (g t)) atTop (𝓝 0) := by
  let c : ℝ → ℝ := fun t => min (max t a) b
  have hct (t : ℝ) : c t ∈ Icc a b :=
    ⟨le_min (le_max_right t a) hab, min_le_right _ _⟩
  have hce (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    simp only [c, max_eq_left ht.1, min_eq_left ht.2]
  have hg' := absorption_clamped_gram g (fun α i j => (hg α i j).continuousOn) hab hsub
  have hQ' := absorption_clamped_quantity Q hQ hab hsub
  have he' : (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal
      ((g (c t)).inner x (gradFun (g (c t)) ρ x) (gradFun (g (c t)) ρ x))
      ∂riemannianVolumeMeasure I M (g (c t))) < ⊤ := by
    have heq : (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal
        ((g (c t)).inner x (gradFun (g (c t)) ρ x) (gradFun (g (c t)) ρ x))
        ∂riemannianVolumeMeasure I M (g (c t))) =
        ∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal
          ((g t).inner x (gradFun (g t) ρ x) (gradFun (g t) ρ x))
          ∂riemannianVolumeMeasure I M (g t) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hce t ht]
    rwa [heq]
  obtain ⟨hi, hl⟩ := absorption_spacetime_cutoff_error (fun t => g (c t)) hg'
    (fun t => Q (c t)) hQ' ρ hA (fun t _ x => hQbound (c t) (hct t) x) he'
  have heq (n : ℕ) :
      (fun t => ∫ x, Q (c t) x ^ 2 * (g (c t)).inner x
        (gradFun (g (c t)) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
        (gradFun (g (c t)) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
        ∂riemannianVolumeMeasure I M (g (c t))) =ᵐ[volume.restrict (Icc a b)]
      (fun t => ∫ x, Q t x ^ 2 * (g t).inner x
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
        (gradFun (g t) (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)) x)
        ∂riemannianVolumeMeasure I M (g t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hce t ht]
  exact ⟨fun n => (hi n).congr (heq n),
    hl.congr' (Eventually.of_forall fun n => integral_congr_ae (heq n))⟩

private lemma absorption_positive_energy_estimate
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : AbsorptionMetricSmooth g J) (Q : ℝ → C^∞⟮I, M; ℝ⟯)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (J ×ˢ univ))
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ)
    (F : ℝ → ℝ) (hF : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F J)
    {s t B : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ J)
    (hrate : ∀ r ∈ Icc s t, ∀ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g r x ≤ B)
    (hreaction : ∀ ε > 0, ∀ r ∈ Icc s t, ∀ x, absorptionSmoothPositiveD ε (Q r x - F r) *
      (deriv (fun v => Q v x) r - deriv F r - ΔG (g r) (Q r) x) ≤ 0)
    (hqpos : ∀ r ∈ Icc s t, ∀ x, 0 ≤ Q r x)
    (hFpos : ∀ r ∈ Icc s t, 0 ≤ F r)
    (hi : IntegrableOn (fun r => ∫ x, Q r x ^ 2 *
      (g r).inner x (gradFun (g r) χ x) (gradFun (g r) χ x)
      ∂riemannianVolumeMeasure I M (g r)) (Icc s t)) :
    (∫ x, χ x ^ 2 * (max (Q t x - F t) 0) ^ 2 ∂riemannianVolumeMeasure I M (g t)) ≤
    Real.exp (|B| * (t - s)) *
      ((∫ x, χ x ^ 2 * (max (Q s x - F s) 0) ^ 2 ∂riemannianVolumeMeasure I M (g s)) +
        2 * ∫ r in s..t, ∫ x, Q r x ^ 2 *
          (g r).inner x (gradFun (g r) χ x) (gradFun (g r) χ x)
          ∂riemannianVolumeMeasure I M (g r)) := by
  have ht := absorption_regularized_integral_limit (g t) (Q t) χ hχ
    (hqpos t ⟨hst, le_rfl⟩) (hFpos t ⟨hst, le_rfl⟩)
  have hs := absorption_regularized_integral_limit (g s) (Q s) χ hχ
    (hqpos s ⟨le_rfl, hst⟩) (hFpos s ⟨le_rfl, hst⟩)
  apply le_of_tendsto_of_tendsto ht ((hs.add_const _).const_mul _) (Eventually.of_forall ?_)
  intro n
  exact absorption_local_energy_estimate g hJ hg Q hQ χ hχ (by positivity) F hF hst hsub
    hrate (hreaction _ (by positivity)) hqpos hFpos hi

omit [I.Boundaryless] in
private lemma absorption_square_integrable (g : SmoothRiemannianMetric I M)
    (q : C^∞⟮I, M; ℝ⟯) (hq : ∀ x, 1 ≤ q x)
    (hi : Integrable (fun x => q x ^ 3) (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => q x ^ 2) (riemannianVolumeMeasure I M g) := by
  apply hi.mono' (q.contMDiff.continuous.pow 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change q x ^ 2 ≤ q x ^ 3
  nlinarith [sq_nonneg (q x), mul_nonneg (sq_nonneg (q x)) (sub_nonneg.mpr (hq x))]

omit [I.Boundaryless] in
private lemma absorption_positive_integrable (g : SmoothRiemannianMetric I M)
    (q : C^∞⟮I, M; ℝ⟯) (hq : ∀ x, 0 ≤ q x) {F : ℝ} (hF : 0 ≤ F)
    (hi : Integrable (fun x => q x ^ 2) (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => (max (q x - F) 0) ^ 2) (riemannianVolumeMeasure I M g) := by
  have hc : Continuous (fun x => (max (q x - F) 0) ^ 2) :=
    ((q.contMDiff.continuous.sub continuous_const).max continuous_const).pow 2
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hF) (hq x)) 2

omit [I.Boundaryless] in
private lemma absorption_cutoff_integral_limit (g : SmoothRiemannianMetric I M)
    (q ρ : C^∞⟮I, M; ℝ⟯) (hq : ∀ x, 0 ≤ q x) {F : ℝ} (hF : 0 ≤ F)
    (hi : Integrable (fun x => q x ^ 2) (riemannianVolumeMeasure I M g)) :
    Tendsto (fun n : ℕ => ∫ x,
      DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1) x ^ 2 *
        (max (q x - F) 0) ^ 2 ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, (max (q x - F) 0) ^ 2 ∂riemannianVolumeMeasure I M g)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_integral_of_dominated_convergence (fun x => q x ^ 2)
  · intro n
    have hc := (DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)).contMDiff.continuous
    have hq' : Continuous (fun x => (max (q x - F) 0) ^ 2) :=
      ((q.contMDiff.continuous.sub continuous_const).max continuous_const).pow 2
    exact ((hc.pow 2).mul hq').aestronglyMeasurable
  · exact hi
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hχ := DifferentialGeometry.Analysis.sublevelCutoff_mem_Icc ρ ((n : ℝ) + 1) x
    have hχ2 : DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1) x ^ 2 ≤ 1 := by
      nlinarith [hχ.1, hχ.2]
    exact (mul_le_of_le_one_left (sq_nonneg _) hχ2).trans
      (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hF) (hq x)) 2)
  · filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [hn.eventually
      (DifferentialGeometry.Analysis.sublevelCutoff_eventually_eq_one ρ x)]
      with n hn
    rw [hn, one_pow, one_mul]

private lemma absorption_global_energy_estimate
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : AbsorptionMetricSmooth g J) (Q : ℝ → C^∞⟮I, M; ℝ⟯)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (J ×ˢ univ))
    (ρ : C^∞⟮I, M; ℝ⟯) (hρ : ∀ R : ℝ, IsCompact {x | ρ x ≤ R})
    {a b A : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) (hA : 0 ≤ A)
    (hQbound : ∀ r ∈ Icc a b, ∀ x, 0 ≤ Q r x ∧ Q r x ≤ A * ρ x)
    (he : (∫⁻ r in Icc a b, ∫⁻ x, ENNReal.ofReal
      ((g r).inner x (gradFun (g r) ρ x) (gradFun (g r) ρ x))
      ∂riemannianVolumeMeasure I M (g r)) < ⊤)
    (F : ℝ → ℝ) {J' : Set ℝ} (hJ' : IsOpen J') (hJJ : J' ⊆ J)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F J')
    {s t B : ℝ} (hst : s ≤ t) (has : a ≤ s) (htb : t ≤ b) (hsub' : Icc s t ⊆ J')
    (hrate : ∀ r ∈ Icc s t, ∀ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g r x ≤ B)
    (hreaction : ∀ ε > 0, ∀ r ∈ Icc s t, ∀ x, absorptionSmoothPositiveD ε (Q r x - F r) *
      (deriv (fun v => Q v x) r - deriv F r - ΔG (g r) (Q r) x) ≤ 0)
    (hFpos : ∀ r ∈ Icc s t, 0 ≤ F r)
    (his : Integrable (fun x => Q s x ^ 2) (riemannianVolumeMeasure I M (g s)))
    (hit : Integrable (fun x => Q t x ^ 2) (riemannianVolumeMeasure I M (g t))) :
    (∫ x, (max (Q t x - F t) 0) ^ 2 ∂riemannianVolumeMeasure I M (g t)) ≤
    Real.exp (|B| * (t - s)) *
      (∫ x, (max (Q s x - F s) 0) ^ 2 ∂riemannianVolumeMeasure I M (g s)) := by
  have hstsub : Icc s t ⊆ Icc a b := fun _ hr => ⟨has.trans hr.1, hr.2.trans htb⟩
  let χ (n : ℕ) := DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)
  let e (n : ℕ) (r : ℝ) := ∫ x, Q r x ^ 2 *
    (g r).inner x (gradFun (g r) (χ n) x) (gradFun (g r) (χ n) x)
    ∂riemannianVolumeMeasure I M (g r)
  obtain ⟨hi, hl⟩ := absorption_slab_cutoff_error g hg Q hQ ρ hab hsub hA hQbound he
  have hχ (n : ℕ) : HasCompactSupport (χ n) :=
    DifferentialGeometry.Analysis.hasCompactSupport_sublevelCutoff ρ (by positivity) (hρ _)
  have hep (n : ℕ) (r : ℝ) : 0 ≤ e n r :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (absorption_inner_nonneg (g r) x _))
  have hele (n : ℕ) : (∫ r in s..t, e n r) ≤ ∫ r in Icc a b, e n r := by
    rw [intervalIntegral.integral_of_le hst]
    apply setIntegral_mono_set (hi n) (Eventually.of_forall (hep n))
    exact Eventually.of_forall fun r hr => hstsub ⟨hr.1.le, hr.2⟩
  have hn (n : ℕ) :
      (∫ x, χ n x ^ 2 * (max (Q t x - F t) 0) ^ 2 ∂riemannianVolumeMeasure I M (g t)) ≤
      Real.exp (|B| * (t - s)) *
        ((∫ x, χ n x ^ 2 * (max (Q s x - F s) 0) ^ 2 ∂riemannianVolumeMeasure I M (g s)) +
          2 * ∫ r in Icc a b, e n r) := by
    have hb := absorption_positive_energy_estimate g hJ'
      (fun α i j => (hg α i j).mono (prod_mono_left hJJ)) Q
      (hQ.mono (prod_mono_left hJJ)) (χ n) (hχ n) F hF hst hsub' hrate
      hreaction (fun r hr x => (hQbound r (hstsub hr) x).1) hFpos ((hi n).mono_set hstsub)
    exact hb.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hele n) (show (0 : ℝ) ≤ 2 by norm_num)))
      (Real.exp_pos _).le)
  have hlt := absorption_cutoff_integral_limit (g t) (Q t) ρ
    (fun x => (hQbound t ⟨has.trans hst, htb⟩ x).1) (hFpos t ⟨hst, le_rfl⟩) hit
  have hls := absorption_cutoff_integral_limit (g s) (Q s) ρ
    (fun x => (hQbound s ⟨has, hst.trans htb⟩ x).1) (hFpos s ⟨le_rfl, hst⟩) his
  have hlim := le_of_tendsto_of_tendsto hlt
    ((hls.add (hl.const_mul 2)).const_mul (Real.exp (|B| * (t - s))))
    (Eventually.of_forall hn)
  simpa only [mul_zero, add_zero] using hlim

omit [I.Boundaryless] in
private lemma absorption_cubic_integral_bound (g : SmoothRiemannianMetric I M)
    (q : C^∞⟮I, M; ℝ⟯) (hq : ∀ x, 1 ≤ q x)
    {M₃ F : ℝ} (hF : 0 < F)
    (hi : Integrable (fun x => q x ^ 3) (riemannianVolumeMeasure I M g))
    (hb : (∫ x, q x ^ 3 ∂riemannianVolumeMeasure I M g) ≤ M₃) :
    (∫ x, (max (q x - F) 0) ^ 2 ∂riemannianVolumeMeasure I M g) ≤ M₃ / F := by
  have hq0 (x : M) : 0 ≤ q x := zero_le_one.trans (hq x)
  have hpos := absorption_positive_integrable g q hq0 hF.le (absorption_square_integrable g q hq hi)
  calc
    (∫ x, (max (q x - F) 0) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        ∫ x, q x ^ 3 / F ∂riemannianVolumeMeasure I M g :=
      integral_mono hpos (hi.div_const F) (fun x => absorption_cubic_tail (hq0 x) hF)
    _ = (∫ x, q x ^ 3 ∂riemannianVolumeMeasure I M g) / F := integral_div _ _
    _ ≤ M₃ / F := div_le_div_of_nonneg_right hb hF.le

private lemma absorption_tail_vanishing {a b t K B M₃ : ℝ}
    (ht : t ∈ Ioc a b) (hK : 0 < K) (e : ℝ → ℝ)
    (hp : ∀ s ∈ Ioc a t, 0 ≤ e s)
    (hi : ∀ s ∈ Ioc a t, e s ≤ M₃ / Real.log (K / (s - a)))
    (he : ∀ s ∈ Ioc a t, e t ≤ Real.exp (|B| * (t - s)) * e s) : e t ≤ 0 := by
  let s : ℕ → ℝ := fun n => a + (t - a) / ((n : ℝ) + 1)
  have hs (n : ℕ) : s n ∈ Ioc a t := by
    have hd : (0 : ℝ) < n + 1 := by positivity
    constructor
    · exact lt_add_of_pos_right a (div_pos (sub_pos.mpr ht.1) hd)
    · dsimp [s]
      have hb : (t - a) / ((n : ℝ) + 1) ≤ t - a :=
        div_le_self (sub_pos.mpr ht.1).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : Tendsto (fun n => Real.log (K / (s n - a))) atTop atTop := by
    have heq (n : ℕ) : K / (s n - a) = (K / (t - a)) * ((n : ℝ) + 1) := by
      dsimp [s]
      field_simp
      ring
    simpa only [heq, Function.comp_def] using Real.tendsto_log_atTop.comp
      (hn.const_mul_atTop (div_pos hK (sub_pos.mpr ht.1)))
  have hlim : Tendsto (fun n => Real.exp (|B| * (b - a)) *
      (M₃ / Real.log (K / (s n - a)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop hlog).const_mul (Real.exp (|B| * (b - a)))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall ?_)
  intro n
  have htime : t - s n ≤ b - a := sub_le_sub ht.2 (hs n).1.le
  calc
    e t ≤ Real.exp (|B| * (t - s n)) * e (s n) := he _ (hs n)
    _ ≤ Real.exp (|B| * (b - a)) * e (s n) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (abs_nonneg B))) (hp _ (hs n))
    _ ≤ Real.exp (|B| * (b - a)) * (M₃ / Real.log (K / (s n - a))) :=
      mul_le_mul_of_nonneg_left (hi _ (hs n)) (Real.exp_pos _).le

omit [I.Boundaryless] in
private lemma absorption_pointwise_of_integral_zero (g : SmoothRiemannianMetric I M)
    (q : C^∞⟮I, M; ℝ⟯) {F : ℝ}
    (hi : Integrable (fun x => (max (q x - F) 0) ^ 2) (riemannianVolumeMeasure I M g))
    (he : (∫ x, (max (q x - F) 0) ^ 2 ∂riemannianVolumeMeasure I M g) ≤ 0) :
    ∀ x, q x ≤ F := by
  let : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  have he0 : (∫ x, (max (q x - F) 0) ^ 2 ∂riemannianVolumeMeasure I M g) = 0 :=
    le_antisymm he (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hi).mp he0
  have hfun := MeasureTheory.Measure.eq_of_ae_eq hae
    (((q.contMDiff.continuous.sub continuous_const).max continuous_const).pow 2) continuous_const
  intro x
  have hx := congrFun hfun x
  have hm : max (q x - F) 0 = 0 := sq_eq_zero_iff.mp hx
  linarith [le_max_left (q x - F) 0]

/-- Exponential reaction removes a noncompact initial end under a uniform cubic mass bound
and finite spacetime energy of a proper smooth exhaustion. The measure, Laplacian and
volume-variation bound all belong to the given moving Riemannian metric. -/
theorem removableEnd_exponential_absorption
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : IsOpen J)
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) α p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (a b B A C lam M₃ K : ℝ) (hab : a < b) (hsub : Icc a b ⊆ J)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hlam : 0 < lam)
    (hrate : ∀ t ∈ Icc a b, ∀ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g t x ≤ B)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ, ℝ) ∞ ell)
    (_hellpos : ∀ x, 1 ≤ ell x) (hproper : ∀ R : ℝ, IsCompact {x | ell x ≤ R})
    (henergy : (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal
      ((g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x))
      ∂riemannianVolumeMeasure I M (g t)) < ⊤)
    (Q : ℝ → C^∞⟮I, M; ℝ⟯)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (J ×ˢ univ))
    (hQbound : ∀ t ∈ Icc a b, ∀ x, 1 ≤ Q t x ∧ Q t x ≤ A * ell x)
    (hPDE : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun r => Q r x) t - ΔG (g t) (Q t) x ≤ C - lam * Real.exp (Q t x))
    (hM : ∀ t ∈ Icc a b,
      Integrable (fun x => Q t x ^ 3) (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, Q t x ^ 3 ∂riemannianVolumeMeasure I M (g t)) ≤ M₃)
    (hK : max (Real.exp 1 * (b - a)) ((1 + C * (b - a)) / lam) ≤ K) :
    ∀ t ∈ Ioc a b, ∀ x, Q t x ≤ Real.log (K / (t - a)) := by
  let ρ : C^∞⟮I, M; ℝ⟯ := ⟨ell, hell⟩
  let F : ℝ → ℝ := fun r => Real.log (K / (r - a))
  let J' := J ∩ Ioi a
  let e : ℝ → ℝ := fun r => ∫ x, (max (Q r x - F r) 0) ^ 2
    ∂riemannianVolumeMeasure I M (g r)
  have hKpos : 0 < K := absorption_K_pos hab ((le_max_left _ _).trans hK)
  have hF : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F J' := by
    apply ContDiffOn.contMDiffOn
    apply ContDiffOn.log
    · exact contDiffOn_const.div (contDiffOn_id.sub contDiffOn_const)
        (fun r hr => sub_ne_zero.mpr hr.2.ne')
    · intro r hr
      exact div_ne_zero hKpos.ne' (sub_ne_zero.mpr hr.2.ne')
  have hFone (r : ℝ) (hr : r ∈ Ioc a b) : 1 ≤ F r :=
    absorption_barrier_ge_one hab ((le_max_left _ _).trans hK) hr
  have hqi (r : ℝ) (hr : r ∈ Icc a b) :=
    absorption_square_integrable (g r) (Q r) (fun x => (hQbound r hr x).1) (hM r hr).1
  have hq0 (r : ℝ) (hr : r ∈ Icc a b) (x : M) : 0 ≤ Q r x :=
    zero_le_one.trans (hQbound r hr x).1
  have hei (r : ℝ) (hr : r ∈ Ioc a b) :
      Integrable (fun x => (max (Q r x - F r) 0) ^ 2) (riemannianVolumeMeasure I M (g r)) :=
    absorption_positive_integrable (g r) (Q r) (hq0 r ⟨hr.1.le, hr.2⟩)
      (zero_le_one.trans (hFone r hr)) (hqi r ⟨hr.1.le, hr.2⟩)
  have hecomp (s t : ℝ) (hs : s ∈ Ioc a b) (ht : t ∈ Ioc a b) (hst : s ≤ t) :
      e t ≤ Real.exp (|B| * (t - s)) * e s := by
    have hstsub : Icc s t ⊆ Icc a b := fun _ hr => ⟨hs.1.le.trans hr.1, hr.2.trans ht.2⟩
    have hstpos (r : ℝ) (hr : r ∈ Icc s t) : r ∈ Ioc a b :=
      ⟨hs.1.trans_le hr.1, hr.2.trans ht.2⟩
    apply absorption_global_energy_estimate g hg Q hQ ρ hproper hab.le hsub hA
      (fun r hr x => ⟨hq0 r hr x, (hQbound r hr x).2⟩) henergy F
      (hJ.inter isOpen_Ioi) inter_subset_left hF hst hs.1.le ht.2
      (fun r hr => ⟨hsub (hstsub hr), (hstpos r hr).1⟩)
      (fun r hr x => hrate r (hstsub hr) x)
    · intro ε hε r hr x
      apply absorption_reaction_nonpositive hε hlam (hPDE r (hstsub hr) x)
      change C - lam * Real.exp (Real.log (K / (r - a))) ≤ deriv F r
      rw [(absorption_barrier_deriv hKpos (hstpos r hr).1).deriv]
      exact absorption_barrier_supersolution hab hC hlam hK (hstpos r hr)
    · intro r hr
      exact zero_le_one.trans (hFone r (hstpos r hr))
    · exact hqi s ⟨hs.1.le, hs.2⟩
    · exact hqi t ⟨ht.1.le, ht.2⟩
  intro t ht
  have hezero : e t ≤ 0 := by
    apply absorption_tail_vanishing ht hKpos e
    · intro s _
      exact integral_nonneg (fun _ => sq_nonneg _)
    · intro s hs
      have hsb : s ∈ Ioc a b := ⟨hs.1, hs.2.trans ht.2⟩
      exact absorption_cubic_integral_bound (g s) (Q s)
        (fun x => (hQbound s ⟨hs.1.le, hsb.2⟩ x).1)
        (zero_lt_one.trans_le (hFone s hsb)) (hM s ⟨hs.1.le, hsb.2⟩).1
        (hM s ⟨hs.1.le, hsb.2⟩).2
    · intro s hs
      exact hecomp s t ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2
  exact absorption_pointwise_of_integral_zero (g t) (Q t) (hei t ht) hezero

end DifferentialGeometry.Analysis.Parabolic
