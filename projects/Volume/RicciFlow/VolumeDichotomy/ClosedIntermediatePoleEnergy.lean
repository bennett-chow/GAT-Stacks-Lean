/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMixtureComposition
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Averaging errors over the actual intermediate closed poles -/
noncomputable section
open Set Filter Function MeasureTheory Manifold ProbabilityTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Testing the intermediate conjugate probabilities and averaging over their
poles reproduces the original conjugate integral, including coincident times. -/
theorem closedKernel_average_earlier_error {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s T h : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hsT : s ≤ T) (hTh : T ≤ h) (hhb : h ≤ b) (p : M)
    (F : M → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ y, ∫⁻ x, F x ∂conjugateKernelMeasure g K T y s
      ∂conjugateKernelMeasure g K h p T) = ∫⁻ x, F x ∂conjugateKernelMeasure g K h p s := by
  have eqn := congrArg ProbabilityMeasure.toMeasure
    (hK.conjugateKernelMixture_conjugate has hsT hTh hhb p)
  change (conjugateKernelMeasure g K h p T).bind (conjugateEvolutionKernel g K s T) =
    conjugateKernelMeasure g K h p s at eqn
  rw [← eqn,Measure.lintegral_bind (conjugateEvolutionKernel g K s T).aemeasurable mF.aemeasurable]
  simp only [hK.conjugateEvolutionKernel_apply has hsT (hTh.trans hhb)]

/-- The spacetime error for kernels based at earlier poles has exactly the
original spacetime error after integration over those poles. No pointwise
density comparison or lower heat kernel bound is needed. -/
theorem closedKernel_average_spacetime_error {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s d T h : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (haT : a < T)
    (hdT : d ≤ T) (hTh : T ≤ h) (hhb : h ≤ b) (p : M) (F : ℝ → M → ℝ)
    (hf : ContinuousOn (uncurry F) (Icc s d ×ˢ univ))
    (hp : ∀ t ∈ Icc s d, ∀ x, 0 ≤ F t x) :
    Measurable (fun y => ∫⁻ t in Icc s d, ∫⁻ x, ENNReal.ofReal (F t x)
      ∂conjugateKernelMeasure g K T y t) ∧
    (∫⁻ y, ∫⁻ t in Icc s d, ∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K T y t
      ∂volume ∂conjugateKernelMeasure g K h p T) =
      ∫⁻ t in Icc s d, ∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K h p t := by
  let S := Icc s d
  let ν := conjugateKernelMeasure g K h p T
  let μ := (volume : Measure ℝ).comap (Subtype.val : S → ℝ)
  let J (t : ℝ) (y : M) := ∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K T y t
  have slice (t : S) : Continuous (F t) := hf.comp_continuous
    (continuous_const.prodMk continuous_id) fun x => ⟨t.property,mem_univ x⟩
  have times : S ⊆ Icc a T := Icc_subset_Icc has hdT
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate haT.le hTh hhb p
  let : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    simpa only [image_univ,Subtype.range_coe] using
      (isCompact_Icc : IsCompact (Icc s d)).measure_lt_top (μ := volume)⟩
  have joint : Measurable (uncurry (fun (t : S) (y : M) => J t y)) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro y
      have realC := (hK.continuousOn_conjugate_moving_integral hg haT (hTh.trans hhb) y
        times F hf).domRestrict
      apply (ENNReal.continuous_ofReal.comp realC).congr
      intro t
      let : IsProbabilityMeasure (conjugateKernelMeasure g K T y t) :=
        hK.isProbabilityMeasure_conjugate (times t.property).1 (times t.property).2
          (hTh.trans hhb) y
      exact ofReal_integral_eq_lintegral_ofReal
        ((slice t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (.of_forall (hp t t.property))
    · intro t
      have mf := (slice t).measurable.ennreal_ofReal.lintegral_kernel
        (κ := conjugateEvolutionKernel g K t T)
      simpa only [hK.conjugateEvolutionKernel_apply (times t.property).1 (times t.property).2
        (hTh.trans hhb)] using mf
  constructor
  · have m := joint.lintegral_prod_left (μ := μ)
    change Measurable fun y => ∫⁻ t in Icc s d, J t y
    have eqn (y : M) : (∫⁻ t : S, J t y ∂μ) = ∫⁻ t in Icc s d, J t y :=
      lintegral_subtype_comap measurableSet_Icc (fun t => J t y)
    exact (congrArg Measurable (funext eqn)).mp m
  calc
    _ = ∫⁻ y, ∫⁻ t : S, J t y ∂μ ∂ν := lintegral_congr fun y =>
      (lintegral_subtype_comap measurableSet_Icc (fun t => J t y)).symm
    _ = ∫⁻ t : S, ∫⁻ y, J t y ∂ν ∂μ := (lintegral_lintegral_swap joint.aemeasurable).symm
    _ = ∫⁻ t : S, ∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K h p t ∂μ :=
      lintegral_congr fun t => closedKernel_average_earlier_error hK (times t.property).1
        (times t.property).2 hTh hhb p _ (slice t).measurable.ennreal_ofReal
    _ = _ := lintegral_subtype_comap (μ := volume) (s := Icc s d) measurableSet_Icc
      (fun t => ∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K h p t)

end RicciFlow.VolumeDichotomy
