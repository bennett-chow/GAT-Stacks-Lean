/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.InformationComparison
/-!
# Sharp logarithmic Sobolev inequalities

The forward and reverse bounds have coefficient t-s; the square form has
coefficient 4(t-s), including signs and zeros of smooth real initial data.
Reverse information control also allows continuous nonnegative data. The proof
uses actual same-K information monotonicity and entropy dissipation. It does not
assert the stronger signed weighted deficit identities or equality rigidity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Reverse logarithmic Sobolev holds for continuous nonnegative initial data,
including initial zeros and identically zero data. -/
theorem kernelEvolution_reverse_logSobolev
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    (t-s) * ((g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) / kernelEvolution g K s φ t x) ≤
    (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
      (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
        Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) := by
  let A := kernelHeatInformation g K s t φ x
  have ha := kernelHeatInformation_antitoneOn_positive hK hg has hst htb φ hφ hφ₀ hSR x
  have hi := (kernelEvolution_log_entropy hK hg has hst htb φ hφ hφ₀ x).1
  have hl : (t-s) * A t ≤ ∫ r in s..t, A r := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hst.le
      (intervalIntegrable_const (c := A t)) hi
      (fun r hr => ha ⟨hr.1,hr.2.le⟩ ⟨hst,le_rfl⟩ hr.2.le)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  rw [(entropy_conjugateKernel_eq_information hK hg has hst htb φ hφ hφ₀ x).2]
  dsimp only [A] at hl
  rw [kernelHeatInformation_terminal] at hl
  exact hl

/-- Both sharp logarithmic Sobolev inequalities for positive smooth data.
The initial and terminal gradients use their own slice metrics. -/
theorem kernelEvolution_two_logSobolev
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    ((t-s) * ((g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) / kernelEvolution g K s φ t x) ≤
      (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s)) ∧
    ((∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
      (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
        Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) ≤
      (t-s) * ∫ y, (g s).inner y (gradientFun (g s) φ y)
        (gradientFun (g s) φ y) / φ y ∂conjugateKernelMeasure g K t x s) := by
  have hφ₀ (y : M) := (hφpos y).le
  refine ⟨kernelEvolution_reverse_logSobolev hK hg has hst htb φ hφ.continuous hφ₀ hSR x, ?_⟩
  let A := kernelHeatInformation g K s t φ x
  have ha := kernelHeatInformation_antitoneOn hK hg has hst htb φ hφ hφpos hSR x
  have hi := (kernelEvolution_log_entropy hK hg has hst htb φ hφ.continuous hφ₀ x).1
  have hu : (∫ r in s..t, A r) ≤ (t-s) * A s := by
    have h := intervalIntegral.integral_mono_on hst.le hi
      (intervalIntegrable_const (c := A s))
      (fun r hr => ha ⟨le_rfl,hst.le⟩ hr hr.1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  rw [(entropy_conjugateKernel_eq_information hK hg has hst htb φ hφ.continuous hφ₀ x).2]
  dsimp only [A] at hu
  rw [kernelHeatInformation_initial,hK.kernelEvolution_eq_integral has hst.le htb] at hu
  exact hu

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
/-- The information of a strictly positive squared perturbation is bounded by
four times the original gradient square, uniformly as epsilon decreases to zero. -/
theorem gradient_sq_add_pos_information_le (g : SmoothRiemannianMetric I M)
    (w : M → ℝ) {x : M} (hw : MDifferentiableAt I 𝓘(ℝ, ℝ) w x)
    {ε : ℝ} (hε : 0 < ε) :
    g.inner x (gradientFun g (fun y => (w y)^2+ε) x)
      (gradientFun g (fun y => (w y)^2+ε) x) / ((w x)^2+ε) ≤
        4 * g.inner x (gradientFun g w x) (gradientFun g w x) := by
  have hgrad : gradientFun g (fun y => (w y)^2+ε) x = (2*w x) • gradientFun g w x := by
    have hwsq : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (w y)^2) x := by
      convert hw.pow 2 using 1
    rw [gradientFun_add g hwsq (mdifferentiableAt_const (c := ε)),
      gradientFun_const,add_zero]
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] using gradientFun_pow g 1 hw
  rw [hgrad]
  simp only [map_smul,smul_apply,smul_eq_mul]
  apply (div_le_iff₀ (by positivity : 0 < (w x)^2+ε)).mpr
  have hn := metric_inner_self_nonneg g x (gradientFun g w x)
  nlinarith [mul_nonneg hε.le hn]

/-- The sharp square form allows signs and zeros of the original smooth function.
The epsilon limit uses continuity of z log z, with no reciprocal limit at zeros. -/
theorem kernelEvolution_logSobolev_square
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    (∫ y, (w y)^2 * Real.log ((w y)^2) ∂conjugateKernelMeasure g K t x s) -
      (∫ y, (w y)^2 ∂conjugateKernelMeasure g K t x s) *
        Real.log (∫ y, (w y)^2 ∂conjugateKernelMeasure g K t x s) ≤
      4*(t-s) * ∫ y, (g s).inner y (gradientFun (g s) w y)
        (gradientFun (g s) w y) ∂conjugateKernelMeasure g K t x s := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hG : Continuous (fun y => (g s).inner y (gradientFun (g s) w y)
      (gradientFun (g s) w y)) := TangentBundle.continuous_g_inner_of_smooth_sections (g s)
        ⟨gradientFun (g s) w,gradientFun_smooth (g s) hw⟩
        ⟨gradientFun (g s) w,gradientFun_smooth (g s) hw⟩
  have happrox (ε : ℝ) (hε : 0 < ε) :
      (∫ y, ((w y)^2+ε) * Real.log ((w y)^2+ε) ∂μ) -
        (∫ y, (w y)^2+ε ∂μ) * Real.log (∫ y, (w y)^2+ε ∂μ) ≤
        4*(t-s) * ∫ y, (g s).inner y (gradientFun (g s) w y) (gradientFun (g s) w y) ∂μ := by
    have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (w y)^2+ε) := (hw.pow 2).add contMDiff_const
    have hp (y : M) : 0 < (w y)^2+ε := by positivity
    have hF := TangentBundle.continuous_g_inner_of_smooth_sections (g s)
      ⟨gradientFun (g s) (fun y => (w y)^2+ε),gradientFun_smooth (g s) hφ⟩
      ⟨gradientFun (g s) (fun y => (w y)^2+ε),gradientFun_smooth (g s) hφ⟩
    have hi : Integrable (fun y => (g s).inner y
        (gradientFun (g s) (fun y => (w y)^2+ε) y)
        (gradientFun (g s) (fun y => (w y)^2+ε) y) / ((w y)^2+ε)) μ :=
      (hF.div hφ.continuous (fun y => (hp y).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiG : Integrable (fun y => 4 * (g s).inner y (gradientFun (g s) w y)
        (gradientFun (g s) w y)) μ :=
      (continuous_const.mul hG).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hb := integral_mono hi hiG
      (fun y => gradient_sq_add_pos_information_le (g s) w (hw.mdifferentiable (by simp) y) hε)
    have h := (kernelEvolution_two_logSobolev hK hg has hst htb _ hφ hp hSR x).2
    have hc := h.trans (mul_le_mul_of_nonneg_left hb (sub_pos.mpr hst).le)
    rw [integral_const_mul] at hc
    nlinarith
  have hc : Continuous (fun p : ℝ × M => (w p.2)^2+p.1) :=
    (hw.continuous.comp continuous_snd).pow 2 |>.add continuous_fst
  have hmass : Continuous (fun ε : ℝ => ∫ y, (w y)^2+ε ∂μ) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous hc (s := univ) isCompact_univ)
  have hent : Continuous (fun ε : ℝ => ∫ y,
      ((w y)^2+ε) * Real.log ((w y)^2+ε) ∂μ) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous
        (f := fun ε y => ((w y)^2+ε) * Real.log ((w y)^2+ε))
        (Real.continuous_mul_log.comp hc) (s := univ) isCompact_univ)
  have hlim := (hent.sub (Real.continuous_mul_log.comp hmass)).continuousAt (x := (0 : ℝ))
  have hbound := le_of_tendsto (hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (Filter.mem_of_superset self_mem_nhdsWithin (fun ε hε => happrox ε hε))
  simpa only [Pi.sub_apply,Function.comp_apply,add_zero,μ] using hbound
end RicciFlow.Analysis.Heat.Evolving
