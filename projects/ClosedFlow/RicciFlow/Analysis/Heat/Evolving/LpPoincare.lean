/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LpPoincareAboveTwo
import RicciFlow.Analysis.Heat.Evolving.LpPoincareBelowTwo
import Mathlib.Analysis.MeanInequalitiesPow

/-! # All finite-exponent C1 Poincare inequalities

Bamler arXiv:2008.07093v3 Theorem 11.1; EntropyRevision ER-HEAT-lp-poincare.
Explicit piecewise norm and powered constants, preserving C(1)=sqrt(pi),
C(2)=2 and the absolute value of the mean. Conditional on the same supplied
kernel, with its existence and Peng pseudolocality remaining separate. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Manifold ProbabilityTheory
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
/-- Explicit dimension-free norm constants for the full finite-exponent Poincare family. -/
def poincareLpConstant (p : ℝ) : ℝ :=
  if p = 1 then Real.sqrt Real.pi
  else if p < 2 then (p + 1) * Real.sqrt Real.pi else Real.sqrt (2 * (p - 1))
/-- Powered constants retaining the sharp endpoint coefficient two. -/
def poincareLpPowerConstant (p : ℝ) : ℝ :=
  if p = 1 then Real.sqrt Real.pi else if p = 2 then 2
  else (2 : ℝ) ^ (p - 1) * max ((poincareLpConstant p) ^ p) 1
lemma poincareLpConstant_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ poincareLpConstant p := by
  unfold poincareLpConstant
  split_ifs <;> positivity
@[simp] lemma poincareLpConstant_one : poincareLpConstant 1 = Real.sqrt Real.pi := by
  simp [poincareLpConstant]
@[simp] lemma poincareLpConstant_two : poincareLpConstant 2 = Real.sqrt 2 := by
  norm_num [poincareLpConstant]
@[simp] lemma poincareLpPowerConstant_one : poincareLpPowerConstant 1 = Real.sqrt Real.pi := by
  simp [poincareLpPowerConstant]
@[simp] lemma poincareLpPowerConstant_two : poincareLpPowerConstant 2 = 2 := by
  norm_num [poincareLpPowerConstant]
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The full centered C1 Poincare inequality, with explicit constants for every real p>=1. -/
theorem kernel_lp_poincare
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : 1 ≤ p) :
    lpNorm (fun y => h y - ∫ z, h z ∂conjugateKernelMeasure g K t x s)
        (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      poincareLpConstant p * Real.sqrt (t - s) *
        lpNorm (fun y => Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  by_cases hp1 : p = 1
  · subst p
    obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
    have hn := memLp_gradient_norm_of_contMDiff (g s) hh
      (Measure.absolutelyContinuous_of_le_smul hdom) 1
    have hc : AEStronglyMeasurable (fun y => h y - ∫ z, h z ∂μ) μ :=
      (hh.continuous.sub continuous_const).aestronglyMeasurable
    have hb := integral_abs_sub_integral_conjugateKernel_le_gradient hK hg has hst htb hh hSR x
    simp only [poincareLpConstant_one, ENNReal.ofReal_one]
    rw [lpNorm_one_eq_integral_norm hc, lpNorm_one_eq_integral_norm hn.aestronglyMeasurable]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_mul Real.pi_pos.le] at hb
    exact hb
  · by_cases hp2 : p < 2
    · have hpgt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      have hb := kernel_lp_poincare_of_one_lt hK hg has hst htb h hh hSR x hpgt
      rw [poincareLpConstant, ite_eq_right hp1, ite_eq_left hp2]
      rw [Real.sqrt_mul Real.pi_pos.le] at hb
      simpa only [mul_assoc] using hb
    · have hb := kernel_lp_poincare_ge_two hK hg has hst htb h hh hSR x (le_of_not_gt hp2)
      simpa only [poincareLpConstant, ite_eq_right hp1, ite_eq_right hp2] using hb
end
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Restoring the mean gives the noncentered norm inequality for every real p>=1. -/
theorem kernel_lp_poincare_uncentered
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : 1 ≤ p) :
    lpNorm h (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      poincareLpConstant p * Real.sqrt (t - s) *
        lpNorm (fun y => Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) +
        |∫ z, h z ∂conjugateKernelMeasure g K t x s| := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let m := ∫ z, h z ∂μ
  have hc : MemLp (fun y => h y - m) (ENNReal.ofReal p) μ :=
    (hh.continuous.sub continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpn : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp
  have htri := lpNorm_add_le (g := fun _ : M => m) hc hpn
  change lpNorm (fun y => h y - m + m) (ENNReal.ofReal p) μ ≤ _ at htri
  simp only [sub_add_cancel] at htri
  rw [lpNorm_const (by positivity : ENNReal.ofReal p ≠ 0)
    (IsProbabilityMeasure.ne_zero μ), probReal_univ, Real.one_rpow, mul_one,
    Real.norm_eq_abs] at htri
  have hb := kernel_lp_poincare hK hg has hst htb h hh hSR x hp
  exact htri.trans (add_le_add_left hb |m|)
end
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Bamler Theorem 11.1 in its powered form, with C(1)=sqrt(pi), C(2)=2
and an absolute value around the mean for every real exponent. -/
theorem kernel_lp_poincare_power
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : 1 ≤ p) :
    (∫ y, |h y| ^ p ∂conjugateKernelMeasure g K t x s) ≤
      poincareLpPowerConstant p * ((t - s) ^ (p / 2) *
        (∫ y, (Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) ^ p ∂conjugateKernelMeasure g K t x s) +
        |∫ z, h z ∂conjugateKernelMeasure g K t x s| ^ p) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let N : M → ℝ := fun y => Real.sqrt ((g s).inner y
    (gradientFun (g s) h y) (gradientFun (g s) h y))
  let m := ∫ y, h y ∂μ
  have hp0 : 0 < p := by linarith
  have hN0 (y : M) : 0 ≤ N y := Real.sqrt_nonneg _
  have hhm : MemLp h (ENNReal.ofReal p) μ :=
    hh.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb := kernel_lp_poincare_uncentered hK hg has hst htb h hh hSR x hp
  change lpNorm h (ENNReal.ofReal p) μ ≤
    poincareLpConstant p * Real.sqrt (t - s) * lpNorm N (ENNReal.ofReal p) μ + |m| at hb
  change (∫ y, |h y| ^ p ∂μ) ≤
    poincareLpPowerConstant p * ((t - s) ^ (p / 2) * (∫ y, (N y) ^ p ∂μ) + |m| ^ p)
  obtain ⟨B, _, hdom⟩ := hK.exists_conjugate_measure_le_smul_volume has hst htb x
  have hn : MemLp N (ENNReal.ofReal p) μ := memLp_gradient_norm_of_contMDiff (g s) hh
    (Measure.absolutelyContinuous_of_le_smul hdom) _
  by_cases hp1 : p = 1
  · subst p
    rw [poincareLpConstant_one, ENNReal.ofReal_one] at hb
    rw [lpNorm_one_eq_integral_norm hhm.aestronglyMeasurable,
      lpNorm_one_eq_integral_norm hn.aestronglyMeasurable] at hb
    simp only [Real.norm_eq_abs, abs_of_nonneg (hN0 _)] at hb
    simp only [poincareLpPowerConstant_one, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hpi : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    nlinarith [mul_le_mul_of_nonneg_right hpi (abs_nonneg m)]
  · by_cases hp2 : p = 2
    · subst p
      have h2 := (kernelEvolution_two_poincare_of_contMDiff_one hK hg has hst htb h hh hSR x).2
      have hhm2 : MemLp h 2 μ := by simpa only [ENNReal.ofReal_ofNat] using hhm
      rw [variance_eq_sub hhm2] at h2
      simp only [Pi.pow_apply] at h2
      have hid : (∫ y, (N y) ^ 2 ∂μ) =
          ∫ y, (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y) ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun y =>
          Real.sq_sqrt (metric_inner_self_nonneg (g s) y _)))
      simp only [poincareLpPowerConstant_two, Real.rpow_two, sq_abs,
        div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
      rw [hid]
      change (∫ y, (h y) ^ 2 ∂μ) - m ^ 2 ≤ _ at h2
      nlinarith [sq_nonneg m]
    · have hA0 := poincareLpConstant_nonneg hp
      have hfirst : 0 ≤ poincareLpConstant p * Real.sqrt (t - s) *
          lpNorm N (ENNReal.ofReal p) μ :=
        mul_nonneg (mul_nonneg hA0 (Real.sqrt_nonneg _)) lpNorm_nonneg
      have hpow := Real.rpow_le_rpow lpNorm_nonneg hb hp0.le
      have hadd :
          (poincareLpConstant p * Real.sqrt (t - s) *
            lpNorm N (ENNReal.ofReal p) μ + |m|) ^ p ≤
          (2 : ℝ) ^ (p - 1) * ((poincareLpConstant p * Real.sqrt (t - s) *
            lpNorm N (ENNReal.ofReal p) μ) ^ p + |m| ^ p) := by
        exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
          ⟨_, hfirst⟩ ⟨_, abs_nonneg m⟩ hp
      have hid : (lpNorm h (ENNReal.ofReal p) μ) ^ p = ∫ y, |h y| ^ p ∂μ := by
        rw [← lpNorm_fun_abs hhm.aestronglyMeasurable]
        exact lpNorm_rpow_eq_integral_of_nonneg
          (by simpa only [Real.norm_eq_abs] using hhm.aestronglyMeasurable.norm)
          (fun y => abs_nonneg _) hp0
      have hidN := lpNorm_rpow_eq_integral_of_nonneg hn.aestronglyMeasurable hN0 hp0
      have hs : (Real.sqrt (t - s)) ^ p = (t - s) ^ (p / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sub_pos.mpr hst).le]
        congr 1
        ring
      rw [Real.mul_rpow (mul_nonneg hA0 (Real.sqrt_nonneg _)) lpNorm_nonneg,
        Real.mul_rpow hA0 (Real.sqrt_nonneg _), hs, hidN] at hadd
      rw [hid] at hpow
      apply (hpow.trans hadd).trans
      rw [poincareLpPowerConstant, ite_eq_right hp1, ite_eq_right hp2]
      have hNint : 0 ≤ ∫ y, (N y) ^ p ∂μ :=
        integral_nonneg (fun y => Real.rpow_nonneg (hN0 y) p)
      have hfirstle := mul_le_mul_of_nonneg_right
        (le_max_left ((poincareLpConstant p) ^ p) 1)
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hst).le (p / 2)) hNint)
      have hmeanle := mul_le_mul_of_nonneg_right
        (le_max_right ((poincareLpConstant p) ^ p) 1) (Real.rpow_nonneg (abs_nonneg m) p)
      have hh := add_le_add hfirstle hmeanle
      have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 1))
      convert hm using 1 <;> ring
end
end RicciFlow.Analysis.Heat.Evolving
