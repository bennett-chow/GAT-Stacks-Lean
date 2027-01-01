/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.MeasureTheory.Information.Herbst
import RicciFlow.Analysis.Heat.Evolving.LogSobolev
import RicciFlow.Geometry.Operator.ExponentialInformation
import RicciFlow.Geometry.Metric.Lipschitz

/-!
# Heat - kernel concentration

Conditional on the canonical kernel contract, the actual conjugate probability
measure satisfies the sharp Herbst bound and the positive - mass conditional mean
bound. The smoothing argument uses the actual initial Riemannian distance and
retains every real exponential parameter. No heat - kernel existence is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Herbst for a smooth test with its actual initial metric gradient bound. -/
theorem conjugateKernel_centered_exp_le_of_gradient_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {L : ℝ}
    (hgrad : ∀ y, (g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y) ≤ L ^ 2)
    (x : M) (ℓ : ℝ) :
    (∫ y, Real.exp (ℓ * (f y - ∫ z, f z ∂conjugateKernelMeasure g K t x s))
      ∂conjugateKernelMeasure g K t x s) ≤ Real.exp ((t - s) * L ^ 2 * ℓ ^ 2) := by
  let ν := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  apply ProbabilityTheory.mgf_centered_le_of_exponential_entropy_bound ν f
  · intro r
    exact (Real.continuous_exp.comp
      (continuous_const.mul hf.continuous)).integrable_of_hasCompactSupport
       (HasCompactSupport.of_compactSpace _)
  · intro r
    have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.exp (r * f y)) :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hf)
    have hb := (kernelEvolution_two_logSobolev hK hg has hst htb
      (fun y => Real.exp (r * f y)) he (fun y => Real.exp_pos _) hSR x).2
    simp_rw [Real.log_exp, gradient_exp_information (g s) (hf.mdifferentiable (by simp) _) r] at hb
    have hid : (∫ y, Real.exp (r * f y) * (r * f y) ∂ν) =
        r * (∫ y, f y * Real.exp (r * f y) ∂ν) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by ring)
    have hcont := normGradSqFun_continuous (g s) hf
    have hil : Integrable (fun y => r ^ 2 * Real.exp (r * f y)*
        (g s).inner y (gradientFun (g s) f y) (gradientFun (g s) f y)) ν :=
      ((continuous_const.mul he.continuous).mul hcont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hir : Integrable (fun y => r ^ 2 * Real.exp (r * f y) * L ^ 2) ν :=
      ((continuous_const.mul he.continuous).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi := integral_mono hil hir (fun y => mul_le_mul_of_nonneg_left (hgrad y) (by positivity))
    have hie : (∫ y, r ^ 2 * Real.exp (r * f y) * L ^ 2 ∂ν) =
        r ^ 2 * L ^ 2 * ProbabilityTheory.mgf f ν r := by
      unfold ProbabilityTheory.mgf
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by ring)
    rw [hie] at hi
    change (∫ y, Real.exp (r * f y) * (r * f y) ∂ν) -
      ProbabilityTheory.mgf f ν r * Real.log (ProbabilityTheory.mgf f ν r) ≤ _ at hb
    rw [hid] at hb
    nlinarith [mul_le_mul_of_nonneg_left hi (sub_pos.mpr hst).le]

/-- The centered exponential bound for genuine metric Lipschitz tests. -/
theorem conjugateKernel_centered_exp_le_of_lipschitz
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (f : M → ℝ) {L : ℝ≥0}
    (hf : ∀ y z, edist (f y) (f z) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g s) y z)
    (x : M) (ℓ : ℝ) :
    (∫ y, Real.exp (ℓ * (f y - ∫ z, f z ∂conjugateKernelMeasure g K t x s))
      ∂conjugateKernelMeasure g K t x s) ≤ Real.exp ((t - s) * (L : ℝ) ^ 2 * ℓ ^ 2) := by
  let ν := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hfc := continuous_of_riemannianEDistOf_lipschitz (g s) hf
  have hfi : Integrable f ν := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hb (ε : ℝ) (hε : 0 < ε) :
      (∫ y, Real.exp (ℓ * (f y - ∫ z, f z ∂ν)) ∂ν) ≤
        Real.exp (2 * |ℓ| * ε + (t - s) * ((L : ℝ)+ε)^2 * ℓ^2) := by
    obtain ⟨h, hh,_hc,_hs, happ, hder⟩ :=
      DifferentialGeometry.Geometry.exists_contMDiff_approximation_of_lipschitz_hasCompactSupport
        (g s) hf (HasCompactSupport.of_compactSpace _) isOpen_univ (subset_univ _) hε
    have hhi : Integrable h ν := hh.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hei : Integrable (fun y => Real.exp (ℓ * (h y - ∫ z, h z ∂ν))) ν :=
      (Real.continuous_exp.comp (continuous_const.mul
        (hh.continuous.sub continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hu := ProbabilityTheory.centered_exp_integral_le_of_uniform_sub_le ν hfi hhi
      (fun y => by simpa only [abs_sub_comm] using (happ y).le) ℓ hei
    have hk := conjugateKernel_centered_exp_le_of_gradient_bound hK hg has hst htb hSR h hh
      (fun y => gradient_sq_le_of_directional_bound (g s) h y (hder y)) x ℓ
    calc
      _ ≤ Real.exp (2 * |ℓ| * ε) * (∫ y, Real.exp (ℓ * (h y - ∫ z, h z ∂ν)) ∂ν) := hu
      _ ≤ Real.exp (2 * |ℓ| * ε) * Real.exp ((t - s) * ((L : ℝ)+ε)^2 * ℓ^2) :=
        mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hc : ContinuousAt (fun ε : ℝ => Real.exp (2 * |ℓ| * ε +
      (t - s) * ((L : ℝ)+ε)^2 * ℓ^2)) 0 := by fun_prop
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hh := ge_of_tendsto (f := fun ε : ℝ => Real.exp (2 * |ℓ| * ε +
      (t - s) * ((L : ℝ)+ε)^2 * ℓ^2)) (x := 𝓝[>] (0 : ℝ)) ht
      (eventually_nhdsWithin_of_forall (fun ε hε => hb ε hε))
  simpa using hh

/-- The conditional mean bound on every positive - mass set for a 1 - Lipschitz test.
The full - mass case is included. All quantities use the same canonical kernel. -/
theorem conjugateKernel_conditional_mean_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (f : M → ℝ)
    (hf : ∀ y z, edist (f y) (f z) ≤ riemannianEDistOf (g s) y z)
    (x : M) {A : Set M} (hA : 0 < (conjugateKernelMeasure g K t x s).real A) :
    |(∫ y in A, f y ∂conjugateKernelMeasure g K t x s) /
      (conjugateKernelMeasure g K t x s).real A -
      ∫ y, f y ∂conjugateKernelMeasure g K t x s| ≤
        2 * Real.sqrt ((t - s) * Real.log (1 / (conjugateKernelMeasure g K t x s).real A)) := by
  let ν := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hfl : ∀ y z, edist (f y) (f z) ≤ ((1 : ℝ≥0) : ℝ≥0∞) *
      riemannianEDistOf (g s) y z := by simpa using hf
  have hfc := continuous_of_riemannianEDistOf_lipschitz (g s) hfl
  apply ProbabilityTheory.abs_setIntegral_div_sub_integral_le_of_mgf_bound ν f
    (hfc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    (fun ℓ => (Real.continuous_exp.comp (continuous_const.mul
      (hfc.sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (sub_pos.mpr hst) _ hA
  intro ℓ
  simpa using conjugateKernel_centered_exp_le_of_lipschitz hK hg has hst htb hSR f hfl x ℓ
end RicciFlow.Analysis.Heat.Evolving
