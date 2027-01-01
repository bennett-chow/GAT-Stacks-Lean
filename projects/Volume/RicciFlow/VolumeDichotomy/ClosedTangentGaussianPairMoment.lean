/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Entropy.PointedPerelman
import RicciFlow.MeasureTheory.Information.GaussianTail
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Tactic.LinearCombination

/-! # Actual second moment from a two-point Gaussian and entropy

Integrating the logarithm of the pair Gaussian against the same conjugate
probability uses the exact entropy mean. No near-center lower witness, volume
bound, curvature radius, or separate first-moment hypothesis is needed.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A literal two-point kernel Gaussian bounds the physical second moment
about either earlier pole. The potential and entropy use the same original
kernel, later pole, source metric, and entropy reference time. -/
theorem actual_kernel_second_moment_le_of_pair_gaussian
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (p x : M) {Q Z : ℝ} (hQ : 0 < Q) (hZ : 0 < Z)
    (hpair : ∀ y : M, K p t x s * K p t y s ≤
      Z * Real.exp (-2 * pointedNashEntropy g K s t p) *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (g s) x y).toReal ^ 2 / (Q * (t - s)))) :
    (∫ y, (riemannianEDistOf (g s) x y).toReal ^ 2
      ∂conjugateKernelMeasure g K t p s) ≤
      Q * (t - s) * (Real.log Z + kernelPotential g K s t p x -
        pointedNashEntropy g K s t p + (Module.finrank ℝ E : ℝ) / 2 +
        (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi)) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let ν := conjugateKernelMeasure g K t p s
  let F := kernelPotential g K s t p
  let N := pointedNashEntropy g K s t p
  let n : ℝ := Module.finrank ℝ E
  let C := Real.log Z + F x - 2 * N + n * Real.log (4 * Real.pi)
  let := hK.isProbabilityMeasure_conjugate has hst.le htb p
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hscale : Real.log (4 * Real.pi * (t - s)) =
      Real.log (4 * Real.pi) + Real.log (t - s) :=
    Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne' hτ.ne'
  have hpoint (y : M) : (riemannianEDistOf (g s) x y).toReal ^ 2 ≤
      Q * (t - s) * (C + F y) := by
    have hx := hK.positive s t has hst htb p x
    have hy := hK.positive s t has hst htb p y
    have hp := Real.rpow_pos_of_pos hτ (-n)
    have he := Real.exp_pos (-2 * N)
    have hl := Real.log_le_log (mul_pos hx hy) (hpair y)
    rw [Real.log_mul hx.ne' hy.ne',
      Real.log_mul (mul_pos (mul_pos hZ he) hp).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos hZ he).ne' hp.ne', Real.log_mul hZ.ne' he.ne',
      Real.log_rpow hτ] at hl
    simp only [Real.log_exp] at hl
    have hf : F x = -Real.log (K p t x s) - n / 2 * Real.log (4 * Real.pi * (t - s)) := rfl
    have hf' : F y = -Real.log (K p t y s) - n / 2 * Real.log (4 * Real.pi * (t - s)) := rfl
    rw [hscale] at hf hf'
    have hh : (riemannianEDistOf (g s) x y).toReal ^ 2 / (Q * (t - s)) ≤ C + F y := by
      change (riemannianEDistOf (g s) x y).toReal ^ 2 / (Q * (t - s)) ≤
        Real.log Z + F x - 2 * N + n * Real.log (4 * Real.pi) + F y
      rw [hf, hf']
      dsimp only [n, N] at hl ⊢
      linear_combination hl
    simpa only [mul_comm (C + F y)] using (div_le_iff₀ (mul_pos hQ hτ)).mp hh
  have hFc : Continuous F := (kernelPotential_contMDiff hK has hst htb p).continuous
  have hFi : Integrable F ν :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDc : Continuous (fun y : M => dist x y) := continuous_const.dist continuous_id
  have hDi : Integrable (fun y : M => dist x y ^ 2) ν :=
    (hDc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFc : Continuous F := (kernelPotential_contMDiff hK has hst htb p).continuous
  have hFi : Integrable F ν :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDc : Continuous (fun y : M => dist x y) := continuous_const.dist continuous_id
  have hDi : Integrable (fun y : M => dist x y ^ 2) ν :=
    (hDc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRi : Integrable (fun y => Q * (t - s) * (C + F y)) ν :=
    ((integrable_const C).add hFi).const_mul _
  have hi := integral_mono hDi hRi hpoint
  rw [integral_const_mul, integral_add (integrable_const C) hFi, integral_const] at hi
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hi
  have hm : (∫ y, F y ∂ν) = N + n / 2 := by
    have hh := pointedNashEntropy_eq_integral_potential hK has hst htb p
    linarith only [hh]
  rw [hm] at hi
  change (∫ y, dist x y ^ 2 ∂ν) ≤ _
  convert hi using 1
  dsimp only [C, F, N, n]
  ring

/-- A bounded actual kernel potential and a Nash floor convert the same pair
Gaussian into a volume-independent physical Dirac first-moment bound. -/
theorem actual_kernel_first_moment_le_of_pair_gaussian_and_potential
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (p x : M) {Q Z A Y : ℝ} (hQ : 0 < Q) (hZ : 0 < Z)
    (hpair : ∀ y : M, K p t x s * K p t y s ≤
      Z * Real.exp (-2 * pointedNashEntropy g K s t p) *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (g s) x y).toReal ^ 2 / (Q * (t - s))))
    (hF : kernelPotential g K s t p x ≤ A)
    (hN : -Y ≤ pointedNashEntropy g K s t p) :
    (∫⁻ y, riemannianEDistOf (g s) x y ∂conjugateKernelMeasure g K t p s) ≤
      ENNReal.ofReal
        (Real.sqrt (Q * max 0 (Real.log Z + A + Y + (Module.finrank ℝ E : ℝ) / 2 +
          (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi))) * Real.sqrt (t - s)) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let ν := conjugateKernelMeasure g K t p s
  let B := max 0 (Real.log Z + A + Y + (Module.finrank ℝ E : ℝ) / 2 +
    (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi))
  let := hK.isProbabilityMeasure_conjugate has hst.le htb p
  have hB : 0 ≤ B := le_max_left _ _
  have hτ : 0 < t - s := sub_pos.mpr hst
  have h₂ := actual_kernel_second_moment_le_of_pair_gaussian hK has hst htb p x hQ hZ hpair
  have hb : Real.log Z + kernelPotential g K s t p x - pointedNashEntropy g K s t p +
      (Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi) ≤ B := by
    have hh := le_max_right 0 (Real.log Z + A + Y + (Module.finrank ℝ E : ℝ) / 2 +
      (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi))
    linarith only [hF, hN, hh]
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hQ.le hτ.le))
  have hc : Continuous (fun y : M => dist x y) := continuous_const.dist continuous_id
  have hi : Integrable (fun y : M => dist x y) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun y : M => dist x y ^ 2) ν :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := ProbabilityTheory.integral_le_sqrt_integral_sq ν hc.aestronglyMeasurable hi₂
  have hm' := hm.trans (Real.sqrt_le_sqrt h₂')
  calc
    _ = ENNReal.ofReal (∫ y, dist x y ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => dist_nonneg)]
      apply lintegral_congr_ae
      filter_upwards with y
      exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (g s) x y)).symm
    _ ≤ ENNReal.ofReal (Real.sqrt (Q * (t - s) * B)) := ENNReal.ofReal_le_ofReal hm'
    _ = _ := by
      congr 1
      rw [show Q * (t - s) * B = (Q * B) * (t - s) by ring,
        Real.sqrt_mul (mul_nonneg hQ.le hB)]

end RicciFlow.VolumeDichotomy
