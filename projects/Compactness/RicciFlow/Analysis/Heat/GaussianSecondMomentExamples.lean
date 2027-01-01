/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import RicciFlow.Analysis.Heat.GaussianSecondMoment
import RicciFlow.Probability.GaussianHeatKernel

/-!
# The Gaussian backward heat kernel attains the dimension bound

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.48
(arXiv 2008.09298v2, `Ex_Rn_Gaussian`) and Proposition 9.18 (`Prop_H_dim_bound`).

The standard Gaussian backward heat kernel `v(t, x) = (4π|t|)^(-n/2) exp(-‖x‖²/(4|t|))` on a
finite-dimensional real inner product space `E` of dimension `n` satisfies every hypothesis of
`four_mul_finrank_le_of_backward_heat_variance_bound` with `H = 4n`, and its variance bound
holds with equality. So the hypotheses are consistent and the bound `4n ≤ H` is sharp.

Main results:
* `gaussianBackwardHeatKernel`, `gaussianBackwardHeatKernel_pos`,
  `contDiffOn_gaussianBackwardHeatKernel`: the kernel is positive and smooth on `(-∞, 0) × E`.
* `hasDerivAt_gaussianBackwardHeatKernel`: it solves `∂ₜ v + Δ v = 0`.
* `integral_gaussianBackwardHeatKernel`: it has mass one.
* `withDensity_gaussianBackwardHeatKernel`: `v_t dx` is the heat measure
  `gaussianHeatMeasure |t| 0 = N(0, 2|t| I)` (by characteristic functions).
* `metricVariance_gaussianBackwardHeatKernel`: `Var(v_t dx) = 4n |t|`.
* `gaussianBackwardHeatKernel_backward_heat_variance_eq`: all hypotheses at once, with equality.
* `four_mul_finrank_le_of_gaussianBackwardHeatKernel`, `n_le_of_gaussianBackwardHeatKernel`: the
  dimension bounds applied to the Gaussian.
-/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped ENNReal NNReal Topology Laplacian RealInnerProductSpace ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The standard Gaussian backward heat kernel `(4π|t|)^(-n/2) exp(-‖x‖²/(4|t|))` on `E`, where
`n` is the dimension. It is written for `t < 0` as `(4π(-t))^(-n/2) exp(‖x‖²/(4t))`. -/
def gaussianBackwardHeatKernel (t : ℝ) (x : E) : ℝ :=
  (4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (‖x‖ ^ 2 / (4 * t))

omit [FiniteDimensional ℝ E] in
/-- The Gaussian backward heat kernel is positive at negative times. -/
theorem gaussianBackwardHeatKernel_pos {t : ℝ} (ht : t < 0) (x : E) :
    0 < gaussianBackwardHeatKernel t x :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos (by positivity) (by linarith)) _) (Real.exp_pos _)

omit [FiniteDimensional ℝ E] in
/-- The Gaussian backward heat kernel is smooth on `(-∞, 0) × E`. -/
theorem contDiffOn_gaussianBackwardHeatKernel {k : ℕ∞} :
    ContDiffOn ℝ k (uncurry (gaussianBackwardHeatKernel (E := E))) (Iio 0 ×ˢ univ) := by
  intro p hp
  have ht : p.1 < 0 := hp.1
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffAt ℝ k
      (fun q : ℝ × E => (4 * Real.pi * -q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2)) p :=
    (contDiffAt_const.mul contDiffAt_fst.neg).rpow_const_of_ne
      (mul_pos (by positivity) (by linarith)).ne'
  have hden : ContDiffAt ℝ k (fun q : ℝ × E => 4 * q.1) p := contDiffAt_const.mul contDiffAt_fst
  have hnum : ContDiffAt ℝ k (fun q : ℝ × E => ‖q.2‖ ^ 2) p := contDiffAt_snd.norm_sq ℝ
  have hq : ContDiffAt ℝ k (fun q : ℝ × E => ‖q.2‖ ^ 2 / (4 * q.1)) p :=
    hnum.div hden (by linarith)
  have h2 : ContDiffAt ℝ k (fun q : ℝ × E => Real.exp (‖q.2‖ ^ 2 / (4 * q.1))) p :=
    Real.contDiff_exp.contDiffAt.comp p hq
  exact h1.mul h2

/-- The Gaussian backward heat kernel solves the backward heat equation `∂ₜ v + Δ v = 0` at
negative times. -/
theorem hasDerivAt_gaussianBackwardHeatKernel {t : ℝ} (ht : t < 0) (x : E) :
    HasDerivAt (fun s => gaussianBackwardHeatKernel s x)
      (-Δ (gaussianBackwardHeatKernel (E := E) t) x) t := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set c : ℝ := (4 * Real.pi * -t) ^ (-n / 2) with hc
  have hpos : 0 < 4 * Real.pi * -t := mul_pos (by positivity) (by linarith)
  have h4t : 4 * t ≠ 0 := by linarith
  -- the spatial Laplacian
  set G : ℝ → ℝ := fun r => c * Real.exp (r / (4 * t)) with hG
  have hG' : ∀ r, HasDerivAt G (c * (Real.exp (r / (4 * t)) * (1 / (4 * t)))) r := fun r =>
    (((hasDerivAt_id' r).div_const (4 * t)).exp).const_mul c
  have hd1 : deriv G = fun r => c * (Real.exp (r / (4 * t)) * (1 / (4 * t))) :=
    funext fun r => (hG' r).deriv
  have hd2 : ∀ r, deriv (deriv G) r =
      c * (Real.exp (r / (4 * t)) * (1 / (4 * t)) * (1 / (4 * t))) := by
    intro r
    rw [hd1]
    exact (((((hasDerivAt_id' r).div_const (4 * t)).exp).mul_const (1 / (4 * t))).const_mul
      c).deriv
  have hGc : ContDiff ℝ 2 G :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.div_const _))
  have hfun : gaussianBackwardHeatKernel (E := E) t = fun y : E => G (‖y - 0‖ ^ 2) := by
    funext y
    simp [gaussianBackwardHeatKernel, hG, hc, hn]
  have hΔ : Δ (gaussianBackwardHeatKernel (E := E) t) x =
      2 * n * (c * (Real.exp (‖x‖ ^ 2 / (4 * t)) * (1 / (4 * t)))) +
        4 * ‖x‖ ^ 2 * (c * (Real.exp (‖x‖ ^ 2 / (4 * t)) * (1 / (4 * t)) * (1 / (4 * t)))) := by
    rw [hfun, laplacian_comp_norm_sub_sq 0 x hGc.contDiffAt, hd2, hd1]
    simp [hn]
  -- the time derivative
  have hA : HasDerivAt (fun s => (4 * Real.pi * -s) ^ (-n / 2))
      ((4 * Real.pi * -1) * (-n / 2) * (4 * Real.pi * -t) ^ (-n / 2 - 1)) t :=
    ((hasDerivAt_neg' t).const_mul (4 * Real.pi)).rpow_const (Or.inl hpos.ne')
  have hE : HasDerivAt (fun s => Real.exp (‖x‖ ^ 2 / (4 * s)))
      (Real.exp (‖x‖ ^ 2 / (4 * t)) * ((0 * (4 * t) - ‖x‖ ^ 2 * (4 * 1)) / (4 * t) ^ 2)) t :=
    ((hasDerivAt_const t (‖x‖ ^ 2)).div ((hasDerivAt_id' t).const_mul 4) h4t).exp
  have hprod : HasDerivAt (fun s => gaussianBackwardHeatKernel s x) _ t := hA.mul hE
  rw [hΔ]
  convert hprod using 1
  rw [Real.rpow_sub_one hpos.ne', ← hc]
  field_simp
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian backward heat kernel has mass one at every negative time. -/
theorem integral_gaussianBackwardHeatKernel {t : ℝ} (ht : t < 0) :
    ∫ x : E, gaussianBackwardHeatKernel t x = 1 := by
  have hpos : 0 < 4 * Real.pi * -t := mul_pos (by positivity) (by linarith)
  have hb : 0 < -(4 * t)⁻¹ := by
    have : 4 * t < 0 := by linarith
    simpa using inv_lt_zero.mpr this
  have hfun : (fun x : E => gaussianBackwardHeatKernel t x) = fun x =>
      (4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(-(4 * t)⁻¹) * ‖x‖ ^ 2) := by
    funext x
    simp only [gaussianBackwardHeatKernel, neg_neg]
    congr 2
    field_simp
  rw [hfun, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have hpi : Real.pi / -(4 * t)⁻¹ = 4 * Real.pi * -t := by
    field_simp
  rw [hpi, neg_div, Real.rpow_neg hpos.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne']

/-- The density measure of the Gaussian backward heat kernel at time `t < 0` is the heat
measure `gaussianHeatMeasure |t| 0 = N(0, 2|t| I)` of Example 3.48. -/
theorem withDensity_gaussianBackwardHeatKernel {t : ℝ} (ht : t < 0) :
    (volume : Measure E).withDensity (fun x => ENNReal.ofReal (gaussianBackwardHeatKernel t x)) =
      gaussianHeatMeasure (-t).toNNReal 0 := by
  have hpos : 0 < 4 * Real.pi * -t := mul_pos (by positivity) (by linarith)
  have hint : Integrable (gaussianBackwardHeatKernel (E := E) t) :=
    Integrable.of_integral_ne_zero (by rw [integral_gaussianBackwardHeatKernel ht]; norm_num)
  have : IsFiniteMeasure ((volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (gaussianBackwardHeatKernel t x))) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  set b : ℝ := -(4 * t)⁻¹ with hb
  have hb0 : 0 < b := by
    have : 4 * t < 0 := by linarith
    simpa [hb] using inv_lt_zero.mpr this
  set c : ℝ := (4 * Real.pi * -t) ^ (-(Module.finrank ℝ E : ℝ) / 2) with hc
  have hτ : ((-t).toNNReal : ℝ) = -t := Real.coe_toNNReal _ (by linarith)
  apply Measure.ext_of_charFun
  funext ξ
  -- the Gaussian heat measure
  have hR : charFun (gaussianHeatMeasure (-t).toNNReal (0 : E)) ξ =
      Complex.exp (-((-t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
    rw [gaussianHeatMeasure]
    simp only [zero_add]
    rw [charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    congr 1
    have hs : Real.sqrt (2 * ((-t).toNNReal : ℝ)) ^ 2 = 2 * -t := by
      rw [Real.sq_sqrt (by positivity), hτ]
    have hs' : ((Real.sqrt (2 * ((-t).toNNReal : ℝ)) : ℝ) : ℂ) ^ 2 = 2 * ((-t : ℝ) : ℂ) := by
      exact_mod_cast hs
    push_cast
    rw [mul_pow, hs']
    push_cast
    ring
  -- the density measure
  have hL : charFun ((volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (gaussianBackwardHeatKernel t x))) ξ =
      Complex.exp (-((-t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
    have hcont : Continuous (gaussianBackwardHeatKernel (E := E) t) :=
      continuous_const.mul (Real.continuous_exp.comp ((continuous_norm.pow 2).div_const _))
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul
      hcont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hpt : ∀ x : E, (ENNReal.ofReal (gaussianBackwardHeatKernel t x)).toReal •
        Complex.exp (((⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) =
        (c : ℂ) * Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * ((⟪ξ, x⟫ : ℝ) : ℂ)) := by
      intro x
      rw [ENNReal.toReal_ofReal (gaussianBackwardHeatKernel_pos ht x).le, Complex.real_smul,
        gaussianBackwardHeatKernel, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
        ← Complex.exp_add, real_inner_comm, ← hc]
      congr 2
      rw [hb]
      push_cast
      field_simp
    simp_rw [hpt]
    rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (by simpa using hb0) Complex.I ξ]
    have hpi : (Real.pi : ℂ) / (b : ℂ) = ((4 * Real.pi * -t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]
      congr 1
      rw [hb]
      field_simp
    have hpow : ((4 * Real.pi * -t : ℝ) : ℂ) ^ ((Module.finrank ℝ E : ℂ) / 2) =
        (((4 * Real.pi * -t) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hpos.le]
      push_cast
      rfl
    have hcancel : c * (4 * Real.pi * -t) ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
      rw [hc, neg_div, Real.rpow_neg hpos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne']
    rw [hpi, hpow, ← mul_assoc, ← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_mul]
    congr 1
    rw [hb]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  rw [hL, hR]

/-- **Example 3.48 for the density.** The variance of the Gaussian backward heat kernel at time
`t < 0` is `4 n |t|`. -/
theorem metricVariance_gaussianBackwardHeatKernel {t : ℝ} (ht : t < 0) :
    metricVariance
        ((volume : Measure E).withDensity fun x => ENNReal.ofReal (gaussianBackwardHeatKernel t x))
        ((volume : Measure E).withDensity fun x =>
          ENNReal.ofReal (gaussianBackwardHeatKernel t x)) =
      ENNReal.ofReal (4 * Module.finrank ℝ E * |t|) := by
  rw [withDensity_gaussianBackwardHeatKernel ht, metricVariance_gaussianHeatMeasure, edist_self,
    zero_pow two_ne_zero, zero_add, Real.coe_toNNReal _ (by linarith), abs_of_neg ht]

/-- **Non-vacuity and sharpness.** The Gaussian backward heat kernel satisfies every hypothesis
of `four_mul_finrank_le_of_backward_heat_variance_bound` with `H = 4n`, the variance bound
holding with equality. -/
theorem gaussianBackwardHeatKernel_backward_heat_variance_eq :
    ContDiffOn ℝ 2 (uncurry (gaussianBackwardHeatKernel (E := E))) (Iio 0 ×ˢ univ) ∧
      (∀ t < 0, ∀ x : E, 0 ≤ gaussianBackwardHeatKernel t x) ∧
      (∀ t < 0, ∀ x : E, HasDerivAt (fun s => gaussianBackwardHeatKernel s x)
        (-Δ (gaussianBackwardHeatKernel (E := E) t) x) t) ∧
      (∀ t < 0, ∫ x : E, gaussianBackwardHeatKernel t x = 1) ∧
      ∀ t < 0, metricVariance
          ((volume : Measure E).withDensity fun x =>
            ENNReal.ofReal (gaussianBackwardHeatKernel t x))
          ((volume : Measure E).withDensity fun x =>
            ENNReal.ofReal (gaussianBackwardHeatKernel t x)) =
        ENNReal.ofReal (((4 * Module.finrank ℝ E : ℕ) : ℝ≥0) * |t|) :=
  ⟨contDiffOn_gaussianBackwardHeatKernel (k := 2),
    fun t ht x => (gaussianBackwardHeatKernel_pos ht x).le,
    fun t ht x => hasDerivAt_gaussianBackwardHeatKernel ht x,
    fun t ht => integral_gaussianBackwardHeatKernel ht,
    fun t ht => by
      rw [metricVariance_gaussianBackwardHeatKernel ht]
      push_cast
      ring_nf⟩

/-- The dimension bound applied to the Gaussian backward heat kernel, with all hypotheses
discharged at `H = 4n`: the bound `4n ≤ H` is attained. -/
theorem four_mul_finrank_le_of_gaussianBackwardHeatKernel :
    4 * (Module.finrank ℝ E : ℝ) ≤ ((4 * Module.finrank ℝ E : ℕ) : ℝ≥0) :=
  have h := gaussianBackwardHeatKernel_backward_heat_variance_eq (E := E)
  four_mul_finrank_le_of_backward_heat_variance_bound (μ := volume) h.1 h.2.1 h.2.2.1 h.2.2.2.1
    fun t ht => (h.2.2.2.2 t ht).le

/-- The Euclidean dimension bound applied to the Gaussian backward heat kernel on `ℝⁿ`, with all
hypotheses discharged at `H = 4n`: the bound `n ≤ H / 4` is attained. -/
theorem n_le_of_gaussianBackwardHeatKernel (n : ℕ) :
    (n : ℝ) ≤ (((4 * n : ℕ) : ℝ≥0) : ℝ) / 4 := by
  have h := gaussianBackwardHeatKernel_backward_heat_variance_eq (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at h
  exact n_le_of_backward_heat_variance_bound h.1 h.2.1 h.2.2.1 h.2.2.2.1
    fun t ht => (h.2.2.2.2 t ht).le

end RicciFlow.Analysis.Heat
