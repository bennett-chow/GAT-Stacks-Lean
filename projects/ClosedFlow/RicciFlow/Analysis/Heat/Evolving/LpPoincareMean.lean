/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.C1PowerEntropy
import RicciFlow.Analysis.Heat.Evolving.C1Poincare
import RicciFlow.Geometry.Operator.Gradient.RegularizedAbs
import RicciFlow.MeasureTheory.Information.PowerEntropyBound
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Mean-retaining Poincare bounds above exponent two

The actual kernel log-Sobolev estimate controls growth of the squared Lp norm
while retaining the mean. This gives one continuous powered coefficient on
`Ici 2`, equal to two at the endpoint, for both forms of Bamler I Theorem 11.1
(with the approved absolute value of the signed mean). The simultaneous
continuous coefficient on all of `Ici 1` remains a separate obligation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.Analysis.Heat.Evolving

/-- A continuous powered coefficient for the mean-retaining bound when `2 ≤ p`. -/
def poincareLpPowerConstantAboveTwo (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (p - 1) * (p - 1) ^ (p / 2)

/-- The powered coefficient is continuous including the sharp quadratic endpoint. -/
lemma continuousOn_poincareLpPowerConstantAboveTwo :
    ContinuousOn poincareLpPowerConstantAboveTwo (Ici 2) := by
  unfold poincareLpPowerConstantAboveTwo
  apply ContinuousOn.mul
  · exact continuousOn_const.rpow (continuousOn_id.sub continuousOn_const)
      (fun _ _ => Or.inl (by norm_num))
  · exact (continuousOn_id.sub continuousOn_const).rpow
      (continuousOn_id.div_const 2) (fun p hp => Or.inl (by
        change p - 1 ≠ 0
        have hp' : (2 : ℝ) ≤ p := hp
        linarith))

@[simp] lemma poincareLpPowerConstantAboveTwo_two : poincareLpPowerConstantAboveTwo 2 = 2 := by
  norm_num [poincareLpPowerConstantAboveTwo]

/-- The explicit coefficient satisfies the source convention for a large constant. -/
lemma one_lt_poincareLpPowerConstantAboveTwo {p : ℝ} (hp : 2 ≤ p) :
    1 < poincareLpPowerConstantAboveTwo p := by
  have hfirst : 2 ≤ (2 : ℝ) ^ (p - 1) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 ≤ p - 1 by linarith)
  have hsecond : 1 ≤ (p - 1) ^ (p / 2) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hbound := mul_le_mul hfirst hsecond (by norm_num : (0 : ℝ) ≤ 1)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 1))
  change 1 < (2 : ℝ) ^ (p - 1) * (p - 1) ^ (p / 2)
  linarith

private lemma power_le_of_mean_square_bound {p u m X : ℝ} (hp : 2 ≤ p)
    (hu : 0 ≤ u) (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hsq : u ^ 2 ≤ m ^ 2 + 2 * (p - 1) * X ^ 2) :
    u ^ p ≤ poincareLpPowerConstantAboveTwo p * (X ^ p + m ^ p) := by
  have ha : 0 ≤ 2 * (p - 1) := by linarith
  have hbase : m ^ 2 + 2 * (p - 1) * X ^ 2 ≤
      (2 * (p - 1)) * (X ^ 2 + m ^ 2) := by
    have hprod := mul_nonneg (show 0 ≤ 2 * (p - 1) - 1 by linarith) (sq_nonneg m)
    nlinarith
  have hpow := Real.rpow_le_rpow (sq_nonneg u) (hsq.trans hbase)
    (show 0 ≤ p / 2 by linarith)
  have hid (z : ℝ) (hz : 0 ≤ z) : (z ^ 2) ^ (p / 2) = z ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul hz]
    congr 1
    ring
  have hadd : (X ^ 2 + m ^ 2) ^ (p / 2) ≤
      (2 : ℝ) ^ (p / 2 - 1) * ((X ^ 2) ^ (p / 2) + (m ^ 2) ^ (p / 2)) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      ⟨X ^ 2, sq_nonneg X⟩ ⟨m ^ 2, sq_nonneg m⟩ (show 1 ≤ p / 2 by linarith)
  have hcoeff : (2 * (p - 1)) ^ (p / 2) * (2 : ℝ) ^ (p / 2 - 1) =
      poincareLpPowerConstantAboveTwo p := by
    calc
      _ = (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2 - 1) * (p - 1) ^ (p / 2) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (show 0 ≤ p - 1 by linarith)]
        ring
      _ = poincareLpPowerConstantAboveTwo p := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [show p / 2 + (p / 2 - 1) = p - 1 by ring]
        rfl
  rw [hid u hu, Real.mul_rpow ha (add_nonneg (sq_nonneg X) (sq_nonneg m))] at hpow
  rw [hid X hX, hid m hm] at hadd
  have hout := hpow.trans (mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg ha _))
  simpa only [← mul_assoc, hcoeff] using hout

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual squared Lp norm retains the signed mean before estimating its gradient. -/
theorem kernel_lpNorm_sq_le_mean_sq_add_gradient
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M)
    {p : ℝ} (hp : 2 ≤ p) :
    (lpNorm h (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s)) ^ 2 ≤
      |∫ y, h y ∂conjugateKernelMeasure g K t x s| ^ 2 + 2 * (p - 1) * (t - s) *
        (lpNorm (fun y => Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) (ENNReal.ofReal p)
          (conjugateKernelMeasure g K t x s)) ^ 2 := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  let N : (M → ℝ) → M → ℝ := fun f y =>
    Real.sqrt ((g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y))
  have hm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 1 f) (r : ENNReal) : MemLp (N f) r μ :=
    memLp_gradient_norm_of_contMDiff (g s) hf hac r
  have hM : MemLp h 2 μ := hh.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let A := lpNorm (N h) (ENNReal.ofReal p) μ
  have hmono {q : ℝ} (hq : q ≤ p) : lpNorm (N h) (ENNReal.ofReal q) μ ≤ A :=
    lpNorm_mono_exponent_of_memLp (hm h hh _) (ENNReal.ofReal_le_ofReal hq)
  have hbase : (∫ y, (h y) ^ 2 ∂μ) ≤ |∫ y, h y ∂μ| ^ 2 +
      2 * (t - s) * A ^ 2 := by
    have hb := (kernelEvolution_two_poincare_of_contMDiff_one hK hg has hst htb h hh hSR x).2
    rw [variance_eq_sub hM] at hb
    have hid : (∫ y, (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y) ∂μ) =
        (lpNorm (N h) 2 μ) ^ 2 := by
      rw [lpNorm_two_sq_eq_integral_sq (hm h hh 2).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall (fun y =>
        (Real.sq_sqrt (metric_inner_self_nonneg (g s) y _)).symm))
    have hnorm : lpNorm (N h) 2 μ ≤ A := by
      simpa only [ENNReal.ofReal_ofNat] using hmono hp
    have hs := (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mpr hnorm
    rw [hid] at hb
    simp only [Pi.pow_apply] at hb
    have hout := hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [sq_abs]
    linarith
  have hdelta (δ : ℝ) (hδ : 0 < δ) :
      (lpNorm h (ENNReal.ofReal p) μ) ^ 2 ≤ |∫ y, h y ∂μ| ^ 2 +
        2 * (p - 1) * (t - s) * A ^ 2 + δ ^ 2 := by
    let f : M → ℝ := fun y => Real.sqrt ((h y) ^ 2 + δ ^ 2)
    have hf : ContMDiff I 𝓘(ℝ) 1 f := contMDiff_sqrt_sq_add_sq hh hδ
    have hfpos (y : M) : 0 < f y := Real.sqrt_pos.2 (by positivity)
    have hineq := lpNorm_sq_sub_le_of_power_entropy_bound (μ := μ) hf.continuous hfpos hp
      (C := (t - s) * A ^ 2) (fun q hq => by
        have hb := kernelEvolution_power_entropy_of_pos_contMDiff_one hK hg has hst htb
          f hf hfpos hSR x q
        have hid (y : M) : (g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y) =
            (N f y) ^ 2 := (Real.sq_sqrt (metric_inner_self_nonneg (g s) y _)).symm
        simp_rw [hid] at hb
        have hholder := integral_rpow_mul_sq_le_lpNorm hf.continuous hfpos
          (fun y => Real.sqrt_nonneg _) hq.1 (hm f hf (ENNReal.ofReal q))
        have hpoint (y : M) : ‖N f y‖ ≤ N h y := by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact gradient_norm_sqrt_sq_add_sq_le (g s) (hh.mdifferentiable (by norm_num) y) hδ
        have hn : lpNorm (N f) (ENNReal.ofReal q) μ ≤ A :=
          (lpNorm_mono_real (hm h hh _) hpoint).trans (hmono hq.2.le)
        have hn2 := (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mpr hn
        have hmul := mul_le_mul_of_nonneg_left hn2
          (Real.rpow_nonneg (show 0 ≤ lpNorm f (ENNReal.ofReal q) μ from lpNorm_nonneg) (q - 2))
        have hout := hb.trans (mul_le_mul_of_nonneg_left (hholder.trans hmul) (by positivity))
        convert hout using 1
        ring)
    have hid : (lpNorm f 2 μ) ^ 2 = (∫ y, (h y) ^ 2 ∂μ) + δ ^ 2 := by
      rw [lpNorm_two_sq_eq_integral_sq hf.continuous.aestronglyMeasurable]
      dsimp only [f]
      simp_rw [Real.sq_sqrt (show 0 ≤ (h _) ^ 2 + δ ^ 2 by positivity)]
      rw [integral_add hM.integrable_sq (integrable_const _), integral_const, probReal_univ,
        one_smul]
    have hnorm : lpNorm h (ENNReal.ofReal p) μ ≤ lpNorm f (ENNReal.ofReal p) μ := by
      apply lpNorm_mono_real (hf.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      intro y
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hs := (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mpr hnorm
    rw [hid] at hineq
    nlinarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hbound := hdelta (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  rwa [Real.sq_sqrt hε.le] at hbound

/-- Both terms use the same continuous powered coefficient, including `p = 2`. -/
theorem kernel_lp_poincare_power_ge_two
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : 2 ≤ p) :
    (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
      poincareLpPowerConstantAboveTwo p * ((t - s) ^ (p / 2) *
        (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s) +
        |∫ y, h y ∂conjugateKernelMeasure g K t x s| ^ p) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let N : M → ℝ := fun y => Real.sqrt ((g s).inner y
    (gradientFun (g s) h y) (gradientFun (g s) h y))
  have hp0 : 0 < p := by linarith
  have hhm : MemLp h (ENNReal.ofReal p) μ :=
    hh.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  have hn : MemLp N (ENNReal.ofReal p) μ := memLp_gradient_norm_of_contMDiff (g s) hh
    (Measure.absolutelyContinuous_of_le_smul hdom) _
  have hb := kernel_lpNorm_sq_le_mean_sq_add_gradient hK hg has hst htb h hh hSR x hp
  change (lpNorm h (ENNReal.ofReal p) μ) ^ 2 ≤ |∫ y, h y ∂μ| ^ 2 +
    2 * (p - 1) * (t - s) * (lpNorm N (ENNReal.ofReal p) μ) ^ 2 at hb
  have hsq : (lpNorm h (ENNReal.ofReal p) μ) ^ 2 ≤ |∫ y, h y ∂μ| ^ 2 +
      2 * (p - 1) * (Real.sqrt (t - s) * lpNorm N (ENNReal.ofReal p) μ) ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt (sub_pos.mpr hst).le, mul_assoc] using hb
  have hout := power_le_of_mean_square_bound hp lpNorm_nonneg
    (abs_nonneg (∫ y, h y ∂μ)) (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg) hsq
  have hid : (lpNorm h (ENNReal.ofReal p) μ) ^ p = ∫ y, |h y| ^ p ∂μ := by
    rw [← lpNorm_fun_abs hhm.aestronglyMeasurable]
    exact lpNorm_rpow_eq_integral_of_nonneg
      (by simpa only [Real.norm_eq_abs] using hhm.aestronglyMeasurable.norm)
      (fun y => abs_nonneg _) hp0
  have hidN := lpNorm_rpow_eq_integral_of_nonneg hn.aestronglyMeasurable
    (fun y => Real.sqrt_nonneg ((g s).inner y
      (gradientFun (g s) h y) (gradientFun (g s) h y))) hp0
  have htime : (Real.sqrt (t - s)) ^ p = (t - s) ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sub_pos.mpr hst).le]
    congr 1
    ring
  rw [hid, Real.mul_rpow (Real.sqrt_nonneg _) lpNorm_nonneg, htime, hidN] at hout
  exact hout

/-- The mean-zero source form has the very same coefficient as the uncentered form. -/
theorem kernel_lp_poincare_power_ge_two_of_mean_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (hmean : ∫ y, h y ∂conjugateKernelMeasure g K t x s = 0)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
      poincareLpPowerConstantAboveTwo p * (t - s) ^ (p / 2) *
        (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s) := by
  have hb := kernel_lp_poincare_power_ge_two hK hg has hst htb h hh hSR x hp
  simpa only [hmean, abs_zero, Real.zero_rpow (show p ≠ 0 by linarith),
    add_zero, mul_assoc] using hb

end
end RicciFlow.Analysis.Heat.Evolving
