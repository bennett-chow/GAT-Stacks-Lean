/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelContinuity
import RicciFlow.Analysis.Heat.Evolving.AdjointInjective

/-! # Propagating a vanishing source score toward the diagonal -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Score
open scoped Manifold ContDiff Topology

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s < r) (hrt : r < t)
  (htb : t ≤ b)
include hK has hsr hrt htb

/-- Differentiating the composition law in its source variable represents the
source density variation as the actual adjoint evolution from any intermediate time. -/
theorem kernelSourceDerivative_eq_adjointEvolution (x : M) (v : TangentSpace I x) (y : M) :
    mvfderiv (I := I) (fun z => K z t y s) x v =
      adjointEvolution g K r (fun w => mvfderiv (I := I) (fun z => K z t w r) x v) s y := by
  have har := has.trans hsr.le
  have hρ : Continuous (fun w => K x t w r) :=
    (hK.smooth.contMDiff_spatial har hrt htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  have htest : Continuous (fun w => K w r y s) :=
    (hK.smooth.contMDiff_spatial has hsr (hrt.le.trans htb)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have he : (fun z => K z t y s) = kernelEvolution g K r (fun w => K w r y s) t := by
    funext z
    rw [kernelEvolution, ite_eq_right hrt.ne']
    exact hK.composition s r t has hsr hrt htb z y
  rw [he]
  change (show ℝ from mfderiv I 𝓘(ℝ, ℝ)
    (kernelEvolution g K r (fun w => K w r y s) t) x v) = _
  rw [kernelEvolution_directional_eq_score hK har hrt htb _ htest,
    conjugateKernelMeasure_of_lt g K hrt,
    integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal (by simp),
    adjointEvolution, ite_eq_right hsr.ne]
  apply integral_congr_ae
  filter_upwards [] with w
  rw [ENNReal.toReal_ofReal (hK.positive r t har hrt htb x w).le, smul_eq_mul,
    kernelScore_eq_derivative_div_density hK har hrt htb]
  have hp := (hK.positive r t har hrt htb x w).ne'
  change K x t w r * (K w r y s * (_ / K x t w r)) = K w r y s * _
  field_simp
  rfl

variable [NeZero (Module.finrank ℝ E)]

/-- If a source score vanishes at one earlier time, it vanishes at every
strictly intermediate time. Backward uniqueness is applied to the actual
adjoint evolution furnished by the composition identity. -/
theorem kernelScore_zero_at_intermediate (hg : MetricFamilyLocallySmoothOn g a b)
    (x : M) (v : TangentSpace I x) (hq : ∀ y, kernelScore K t s x v y = 0) :
    ∀ y, kernelScore K t r x v y = 0 := by
  let U : M → ℝ := fun w => mvfderiv (I := I) (fun z => K z t w r) x v
  have he (w : M) : U w = K x t w r * kernelScore K t r x v w := by
    rw [kernelScore_eq_derivative_div_density hK (has.trans hsr.le) hrt htb]
    have hp := (hK.positive r t (has.trans hsr.le) hrt htb x w).ne'
    change (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t w r) x v) =
      K x t w r * ((show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t w r) x v) / K x t w r)
    field_simp
  have hc : Continuous U := by
    have hρ : Continuous (fun w => K x t w r) :=
      (hK.smooth.contMDiff_spatial (has.trans hsr.le) hrt htb).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact (hρ.mul (kernelScore_contMDiff hK (has.trans hsr.le) hrt htb x v).continuous).congr
      (fun w => (he w).symm)
  have hz : ∀ y, adjointEvolution g K r U s y = 0 := by
    intro y
    rw [← kernelSourceDerivative_eq_adjointEvolution hK has hsr hrt htb]
    have hh := hq y
    rw [kernelScore_eq_derivative_div_density hK has (hsr.trans hrt) htb] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right
      (hK.positive s t has (hsr.trans hrt) htb x y).ne'
  have hU := hK.adjointEvolution_eq_zero_imp hg has hsr (hrt.le.trans htb) U hc hz
  intro y
  rw [kernelScore_eq_derivative_div_density hK (has.trans hsr.le) hrt htb]
  exact div_eq_zero_iff.mpr (Or.inl (hU y))

end RicciFlow.HeatTensors
