/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.LocalizedMoments
import RicciFlow.Bamler.Score.FisherTensor
import RicciFlow.Bamler.Score.Fisher
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Canonical source form of Bamler Proposition 4.2

One actual interval kernel serves every time window, pole, exponent and set.
The displayed integrand is the later-pole gradient norm divided by that same
kernel. Universal continuous constants are chosen independently of geometry;
the sharp global second moments remain separate from the localized estimate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Bamler.Score

/-- A common universal constant for both printed all-exponent estimates.
Its definition precedes and is independent of every geometric input. -/
def kernelMomentConstant (n p : ℝ) : ℝ :=
  2 + |Real.Gamma ((n + p) / 2) / Real.Gamma (n / 2)| +
    |(2 : ℝ) ^ (-p / 2) * gaussianLocalizedMomentConstant p *
      (Real.sqrt Real.pi * Real.Gamma ((n + p) / 2) /
        (Real.Gamma ((p + 1) / 2) * Real.Gamma (n / 2)))|

/-- The source convention that unspecified constants exceed one. -/
theorem one_lt_kernelMomentConstant (n p : ℝ) : 1 < kernelMomentConstant n p := by
  unfold kernelMomentConstant
  linarith [abs_nonneg (Real.Gamma ((n + p) / 2) / Real.Gamma (n / 2)),
    abs_nonneg ((2 : ℝ) ^ (-p / 2) * gaussianLocalizedMomentConstant p *
      (Real.sqrt Real.pi * Real.Gamma ((n + p) / 2) /
        (Real.Gamma ((p + 1) / 2) * Real.Gamma (n / 2))))]

private theorem continuousAt_Gamma_pos {r : ℝ} (hr : 0 < r) :
    ContinuousAt Real.Gamma r :=
  (Real.differentiableAt_Gamma (fun m => by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)).continuousAt

/-- Joint continuity in real dimension and exponent on the required source
parameter domain; in particular this applies to every positive integer dimension. -/
theorem continuousOn_kernelMomentConstant :
    ContinuousOn (fun z : ℝ × ℝ => kernelMomentConstant z.1 z.2)
      (Ioi 0 ×ˢ Ici 1) := by
  intro z hz
  have hn : 0 < z.1 := hz.1
  have hp : 1 ≤ z.2 := hz.2
  have hG : ContinuousAt (fun z : ℝ × ℝ => Real.Gamma ((z.1 + z.2) / 2)) z :=
    (continuousAt_Gamma_pos (by linarith : 0 < (z.1 + z.2) / 2)).comp
      (f := fun w : ℝ × ℝ => (w.1 + w.2) / 2) (by fun_prop)
  have hN : ContinuousAt (fun z : ℝ × ℝ => Real.Gamma (z.1 / 2)) z :=
    (continuousAt_Gamma_pos (by linarith : 0 < z.1 / 2)).comp
      (f := fun w : ℝ × ℝ => w.1 / 2) (by fun_prop)
  have hP : ContinuousAt (fun z : ℝ × ℝ => Real.Gamma ((z.2 + 1) / 2)) z :=
    (continuousAt_Gamma_pos (by linarith : 0 < (z.2 + 1) / 2)).comp
      (f := fun w : ℝ × ℝ => (w.2 + 1) / 2) (by fun_prop)
  have hT : ContinuousAt (fun z : ℝ × ℝ => Real.Gamma (1 + z.2 / 2)) z :=
    (continuousAt_Gamma_pos (by linarith : 0 < 1 + z.2 / 2)).comp
      (f := fun w : ℝ × ℝ => 1 + w.2 / 2) (by fun_prop)
  have hn0 : Real.Gamma (z.1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp0 : Real.Gamma ((z.2 + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow (f : ℝ × ℝ → ℝ) (hf : ContinuousAt f z) :
      ContinuousAt (fun w => (2 : ℝ) ^ f w) z :=
    continuousAt_const.rpow hf (Or.inl (by norm_num))
  have hlog : ContinuousAt (fun w : ℝ × ℝ => Real.log 2 ^ (w.2 / 2)) z :=
    continuousAt_const.rpow (by fun_prop) (Or.inl hl.ne')
  have hloc : ContinuousAt (fun w : ℝ × ℝ => gaussianLocalizedMomentConstant w.2) z := by
    unfold gaussianLocalizedMomentConstant
    exact (hpow _ (by fun_prop)).mul ((hpow _ (by fun_prop)).add
      (((hpow _ (by fun_prop)).mul hT).div hlog (Real.rpow_pos_of_pos hl _).ne'))
  exact ((continuousAt_const.add (hG.div hN hn0).abs).add
    (((hpow _ (by fun_prop)).mul hloc).mul
      ((continuousAt_const.mul hG).div (hP.mul hN) (mul_ne_zero hp0 hn0))).abs).continuousWithinAt

private theorem globalCoefficient_le (n p : ℝ) :
    Real.Gamma ((n + p) / 2) / Real.Gamma (n / 2) ≤ kernelMomentConstant n p := by
  unfold kernelMomentConstant
  have h := le_abs_self (Real.Gamma ((n + p) / 2) / Real.Gamma (n / 2))
  linarith [abs_nonneg ((2 : ℝ) ^ (-p / 2) * gaussianLocalizedMomentConstant p *
    (Real.sqrt Real.pi * Real.Gamma ((n + p) / 2) /
      (Real.Gamma ((p + 1) / 2) * Real.Gamma (n / 2))))]

private theorem localizedCoefficient_le (n p : ℝ) :
    (2 : ℝ) ^ (-p / 2) * gaussianLocalizedMomentConstant p *
      (Real.sqrt Real.pi * Real.Gamma ((n + p) / 2) /
        (Real.Gamma ((p + 1) / 2) * Real.Gamma (n / 2))) ≤ kernelMomentConstant n p := by
  unfold kernelMomentConstant
  have h := le_abs_self ((2 : ℝ) ^ (-p / 2) * gaussianLocalizedMomentConstant p *
    (Real.sqrt Real.pi * Real.Gamma ((n + p) / 2) /
      (Real.Gamma ((p + 1) / 2) * Real.Gamma (n / 2))))
  linarith [abs_nonneg (Real.Gamma ((n + p) / 2) / Real.Gamma (n / 2))]

/-- The two exact spellings of the source logarithm agree, including their
totalized zero-mass value; the null-mass integral itself vanishes independently. -/
private theorem log_two_div_eq_neg_log_half (a : ℝ) :
    Real.log (2 / a) = -Real.log (a / 2) := by
  rw [show 2 / a = (a / 2)⁻¹ by simp [div_eq_mul_inv], Real.log_inv]

section Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal later-pole ratio in the source, with its actual metric norm. -/
def kernelGradientRatio (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (t s : ℝ) (x y : M) : ℝ :=
  Real.sqrt ((g t).inner x (gradientFun (g t) (fun z => K z t y s) x)
    (gradientFun (g t) (fun z => K z t y s) x)) / K x t y s

omit [I.Boundaryless] in
/-- Positivity and spatial smoothness of the SAME actual kernel identify the
logarithmic-gradient norm with the source's gradient-over-kernel ratio. -/
theorem kernelLogGradient_norm_eq_ratio
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x y : M) :
    Real.sqrt ((g t).inner x
      (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
      (gradientFun (g t) (fun z => Real.log (K z t y s)) x)) =
        kernelGradientRatio g K t s x y := by
  have hp := hK.positive s t has hst htb x y
  have hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => K z t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const)
  have he := gradientFun_log (g t) (hc.mdifferentiable (by simp) x) hp
  calc
    _ = ‖(metricEuclideanFrame (g t) x).symm
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)‖ :=
      (metricEuclideanFrame_symm_norm (g t) x _).symm
    _ = (K x t y s)⁻¹ * Real.sqrt ((g t).inner x
        (gradientFun (g t) (fun z => K z t y s) x)
        (gradientFun (g t) (fun z => K z t y s) x)) := by
      rw [he, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
        metricEuclideanFrame_symm_norm]
    _ = _ := by unfold kernelGradientRatio; ring

/-- Global source moment with a universal continuous constant. -/
theorem integral_rpow_kernelGradientRatio_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hn : 0 < Module.finrank ℝ E) (x : M) {p : ℝ} (hp : 1 ≤ p) :
    (t - s) ^ (p / 2) *
      (∫ y, kernelGradientRatio g K t s x y ^ p ∂conjugateKernelMeasure g K t x s) ≤
        kernelMomentConstant (Module.finrank ℝ E) p := by
  have h := integral_rpow_kernelLogGradient_le hK hg has hst htb hSR hn x hp
  simp_rw [kernelLogGradient_norm_eq_ratio hK has hst htb] at h
  exact h.trans (globalCoefficient_le _ _)

/-- Localized source moment for every set, including mass zero and one,
with exactly the printed negative-logarithm expression. -/
theorem setIntegral_rpow_kernelGradientRatio_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hn : 0 < Module.finrank ℝ E) (x : M) {p : ℝ} (hp : 1 ≤ p) (A : Set M) :
    (t - s) ^ (p / 2) *
      (∫ y in A, kernelGradientRatio g K t s x y ^ p ∂conjugateKernelMeasure g K t x s) ≤
        kernelMomentConstant (Module.finrank ℝ E) p *
          (conjugateKernelMeasure g K t x s).real A *
          (-Real.log ((conjugateKernelMeasure g K t x s).real A / 2)) ^ (p / 2) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have h := setIntegral_rpow_kernelLogGradient_le_mass_log hK hg has hst htb hSR hn x hp A
  simp_rw [kernelLogGradient_norm_eq_ratio hK has hst htb] at h
  rw [log_two_div_eq_neg_log_half] at h
  apply h.trans
  have hlog : 0 ≤ -Real.log (μ.real A / 2) := by
    by_cases h0 : μ.real A = 0
    · simp [h0]
    · have ha : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      exact neg_nonneg.mpr (Real.log_nonpos (by positivity)
        (by have h := measureReal_le_one (μ := μ) (s := A); linarith))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (localizedCoefficient_le _ _) measureReal_nonneg)
    (Real.rpow_nonneg hlog _)

/-- The exceptional sharp global vector coefficient at p=2 is n/2.
No such coefficient is asserted for the localized estimate. -/
theorem integral_sq_kernelGradientRatio_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    (t - s) * (∫ y, kernelGradientRatio g K t s x y ^ 2
      ∂conjugateKernelMeasure g K t x s) ≤ (Module.finrank ℝ E : ℝ) / 2 := by
  have h := integral_rpow_kernelLogGradient_le hK hg has hst htb hSR hn x
    (p := 2) (by norm_num)
  have hn0 : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hG : Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have he : Real.Gamma (((Module.finrank ℝ E : ℝ) + 2) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) = (Module.finrank ℝ E : ℝ) / 2 := by
    rw [show ((Module.finrank ℝ E : ℝ) + 2) / 2 =
      (Module.finrank ℝ E : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
    field_simp
  simp_rw [kernelLogGradient_norm_eq_ratio hK has hst htb] at h
  simpa only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two, he] using h

/-- The literal unit-direction kernel derivative ratio has sharp coefficient 1/2. -/
theorem integral_sq_kernelDifferentialRatio_le_of_unit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : (g t).inner x v v = 1) :
    (t - s) * (∫ y, (mvfderiv (I := I) (fun z => K z t y s) x v / K x t y s) ^ 2
      ∂conjugateKernelMeasure g K t x s) ≤ 1 / 2 := by
  have h := kernelScore_second_moment_le hK hg has hst htb hSR x v
  simp_rw [kernelScore_eq_differential_div hK has hst htb] at h
  rw [hv] at h
  have h' := mul_le_mul_of_nonneg_left h (sub_pos.mpr hst).le
  convert h' using 1
  field_simp [(sub_pos.mpr hst).ne']

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

/-- Raw locally smooth super-Ricci geometry constructs one original kernel
before ALL time windows and supplies every source variant of Proposition 4.2.
Both outer time faces of every admitted closed window are included. -/
theorem canonical_kernel_gradient_moments
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ r ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    let K := intervalHeatKernel g hJ hg
    IsEvolvingHeatKernelOn g J K ∧
      ∀ s t, s < t → Icc s t ⊆ J → ∀ x : M,
        (∀ p : ℝ, 1 ≤ p →
          (t - s) ^ (p / 2) *
            (∫ y, kernelGradientRatio g K t s x y ^ p ∂conjugateKernelMeasure g K t x s) ≤
              kernelMomentConstant (Module.finrank ℝ E) p) ∧
        (∀ p : ℝ, 1 ≤ p → ∀ A : Set M,
          (t - s) ^ (p / 2) *
            (∫ y in A, kernelGradientRatio g K t s x y ^ p ∂conjugateKernelMeasure g K t x s) ≤
              kernelMomentConstant (Module.finrank ℝ E) p *
                (conjugateKernelMeasure g K t x s).real A *
                (-Real.log ((conjugateKernelMeasure g K t x s).real A / 2)) ^ (p / 2)) ∧
        ((t - s) * (∫ y, kernelGradientRatio g K t s x y ^ 2
          ∂conjugateKernelMeasure g K t x s) ≤ (Module.finrank ℝ E : ℝ) / 2) ∧
        (∀ v : TangentSpace I x, (g t).inner x v v = 1 →
          (t - s) * (∫ y, (mvfderiv (I := I) (fun z => K z t y s) x v / K x t y s) ^ 2
            ∂conjugateKernelMeasure g K t x s) ≤ 1 / 2) := by
  let K := intervalHeatKernel g hJ hg
  have hK := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg
  refine ⟨hK, ?_⟩
  intro s t hst hwindow x
  have hg' := metricFamilyLocallySmoothOn_of_locallySmoothOn hg hwindow
  have hS : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r := by
    intro r hr
    apply hSR r
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2)
      (fun u hu => hwindow ⟨hu.1.le, hu.2.le⟩)
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  exact ⟨fun p hp => integral_rpow_kernelGradientRatio_le (hK s t hst hwindow) hg'
      le_rfl hst le_rfl hS hn x hp,
    fun p hp A => setIntegral_rpow_kernelGradientRatio_le (hK s t hst hwindow) hg'
      le_rfl hst le_rfl hS hn x hp A,
    integral_sq_kernelGradientRatio_le (hK s t hst hwindow) hg' le_rfl hst le_rfl hS hn x,
    fun v hv => integral_sq_kernelDifferentialRatio_le_of_unit (hK s t hst hwindow) hg'
      le_rfl hst le_rfl hS x v hv⟩

end Geometry
end RicciFlow.Bamler.Score
