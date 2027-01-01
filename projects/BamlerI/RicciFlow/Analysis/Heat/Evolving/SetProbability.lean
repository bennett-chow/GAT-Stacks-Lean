/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.Calculus
import RicciFlow.Analysis.Integration.ManifoldDerivative
/-!
# Smooth set probabilities for the actual evolving kernel

The probability of a fixed measurable set is smooth in the later pole.
Its intrinsic derivative is the integral of the actual logarithmic score.
Null sets are exactly the null sets of the earlier volume.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
include I in
omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem compactSecondCountable : SecondCountableTopology M := by
  let : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb

omit [I.Boundaryless] in
/-- Set probabilities are actual density integrals against the earlier volume. -/
theorem conjugateKernelMeasure_real_eq_setIntegral (x : M) {A : Set M}
    (hA : MeasurableSet A) :
    (conjugateKernelMeasure g K t x s).real A = ∫ y in A, K x t y s ∂sliceVolume g s := by
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (fun y => K x t y s) A (sliceVolume g s) :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hp : ∀ᵐ y ∂(sliceVolume g s).restrict A, 0 ≤ K x t y s :=
    Eventually.of_forall fun y => (hK.positive s t has hst htb x y).le
  rw [conjugateKernelMeasure_of_lt g K hst, measureReal_def, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hi hp, ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]

omit [I.Boundaryless] in
/-- Strict kernel positivity gives exactly the null sets of the earlier volume. -/
theorem conjugateKernelMeasure_apply_eq_zero_iff (x : M) (A : Set M) :
    conjugateKernelMeasure g K t x s A = 0 ↔ sliceVolume g s A = 0 := by
  rw [conjugateKernelMeasure_of_lt g K hst]
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  constructor
  · intro h
    exact (withDensity_absolutelyContinuous' hc.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun y =>
        (ENNReal.ofReal_pos.mpr (hK.positive s t has hst htb x y)).ne')) h
  · intro h
    exact withDensity_absolutelyContinuous _ _ h

omit [I.Boundaryless] in
/-- A set and complement of positive volume have kernel probability strictly between zero and
one. -/
theorem conjugateKernelMeasure_real_mem_Ioo_of_volume (x : M) {A : Set M}
    (hA : MeasurableSet A) (hpos : sliceVolume g s A ≠ 0)
    (hcompl : sliceVolume g s Aᶜ ≠ 0) :
    (conjugateKernelMeasure g K t x s).real A ∈ Ioo (0 : ℝ) 1 := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hp : 0 < (conjugateKernelMeasure g K t x s).real A := by
    apply lt_of_le_of_ne measureReal_nonneg
    exact fun he => hpos ((conjugateKernelMeasure_apply_eq_zero_iff hK has hst htb x A).mp
      ((measureReal_eq_zero_iff).mp he.symm))
  have hc : 0 < (conjugateKernelMeasure g K t x s).real Aᶜ := by
    apply lt_of_le_of_ne measureReal_nonneg
    exact fun he => hcompl ((conjugateKernelMeasure_apply_eq_zero_iff hK has hst htb x Aᶜ).mp
      ((measureReal_eq_zero_iff).mp he.symm))
  have hh := measureReal_add_measureReal_compl (μ := conjugateKernelMeasure g K t x s) hA
  rw [probReal_univ] at hh
  exact ⟨hp, by linarith⟩

/-- Every measurable set has a smooth probability as a function of the later pole. -/
theorem conjugateKernelMeasure_real_contMDiff {A : Set M} (hA : MeasurableSet A) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => (conjugateKernelMeasure g K t x s).real A) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  have h := (hK.smooth.contMDiff_spatial has hst htb).integral_smul_continuous
    ((sliceVolume g s).restrict A) (fun p : M × M => K p.1 t p.2 s)
    (fun _ => (1 : ℝ)) continuous_const
  have he : (fun x => (conjugateKernelMeasure g K t x s).real A) =
      fun x => ∫ y in A, K x t y s ∂sliceVolume g s := by
    funext x
    exact conjugateKernelMeasure_real_eq_setIntegral hK has hst htb x hA
  rw [he]
  simpa only [one_smul] using h

omit [I.Boundaryless] in
/-- Multiplying the actual logarithmic score by its kernel recovers the kernel derivative. -/
theorem kernel_mul_score_eq_mfderiv (x y : M) (v : TangentSpace I x) :
    K x t y s * kernelScore K t s x v y =
      mfderiv I 𝓘(ℝ) (fun z => K z t y s) x v := by
  have hk : MDifferentiableAt I 𝓘(ℝ) (fun z => K z t y s) x :=
    ((hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hp := hK.positive s t has hst htb x y
  have hd := (Real.hasDerivAt_log hp.ne').hasFDerivAt
  change K x t y s * (mvfderiv I (Real.log ∘ (fun z => K z t y s)) x v) = _
  rw [mvfderiv_comp_apply x hd.differentiableAt.mdifferentiableAt hk,
    mvfderiv_eq_fderiv, hd.fderiv]
  change K x t y s *
    ((mvfderiv I (fun z => K z t y s) x v) * (K x t y s)⁻¹) =
      mvfderiv I (fun z => K z t y s) x v
  field_simp
/-- The actual pole derivative of a set probability is its same-kernel score integral. -/
theorem conjugateKernelMeasure_real_mfderiv
    {A : Set M} (hA : MeasurableSet A) (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ) (fun z => (conjugateKernelMeasure g K t z s).real A) x v =
      ∫ y in A, kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have he : (fun x => (conjugateKernelMeasure g K t x s).real A) =
      fun x => ∫ y in A, K x t y s ∂sliceVolume g s := by
    funext z
    exact conjugateKernelMeasure_real_eq_setIntegral hK has hst htb z hA
  change mvfderiv I (fun z => (conjugateKernelMeasure g K t z s).real A) x v = _
  rw [he]
  have hd : mvfderiv I (fun z => ∫ y in A, K z t y s ∂sliceVolume g s) x v =
      ∫ y in A, mfderiv I 𝓘(ℝ) (fun z => K z t y s) x v ∂sliceVolume g s :=
    SmoothIntegral.mfderiv_integral_of_contMDiff ((sliceVolume g s).restrict A)
      (fun z y => K z t y s) ((hK.smooth.contMDiff_spatial has hst htb).of_le (by simp)) x v
  rw [hd]
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt g K hst, restrict_withDensity hA,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (hK.positive s t has hst htb x y).le, smul_eq_mul]
  exact (kernel_mul_score_eq_mfderiv hK has hst htb x y v).symm

end RicciFlow.Analysis.Heat.Evolving
