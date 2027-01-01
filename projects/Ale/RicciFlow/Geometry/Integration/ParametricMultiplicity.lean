/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Multiplicity
import RicciFlow.Geometry.Integration.ParametricMetric

/-! # The actual pushforward measure with multiplicity

The pinned unweighted area formula is applied to each measurable target
preimage. Thus the pushforward of the parametrized volume is the actual
Riemannian volume with fiber-count density, without a global injectivity or
covering hypothesis.
-/

noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The pushforward of the actual parametrized volume has the actual fiber
cardinality as its density. Fibers may be infinite. -/
theorem map_withDensity_paramDensity_eq_withDensity_encard
    (g : SmoothRiemannianMetric I M) {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U)
    (hloc : IsLocallyInjective (K.domRestrict f)) :
    Measure.map f ((modelHaar (E := E)).restrict K |>.withDensity
      (fun x => ENNReal.ofReal (paramDensity g f x))) =
      (riemannianVolumeMeasure I M g).withDensity
        (fun y => {x : E | x ∈ K ∧ f x = y}.encard.toENNReal) := by
  have hfm := (hf.continuousOn.mono hKU).aemeasurable (μ := modelHaar (E := E)) hK
  have hfw := hfm.mono_ac (withDensity_absolutelyContinuous
    ((modelHaar (E := E)).restrict K) (fun x => ENNReal.ofReal (paramDensity g f x)))
  refine Measure.ext fun A hA => ?_
  have hpre : MeasurableSet (f ⁻¹' A ∩ K) := by
    have hm : Measurable (fun x : K => f x) :=
      (hf.continuousOn.mono hKU).domRestrict.measurable
    convert (MeasurableEmbedding.subtype_coe hK).measurableSet_image'
      (hA.preimage hm) using 1
    ext x
    simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · exact fun h => ⟨h.2, h.1⟩
    · exact fun h => ⟨h.2, h.1⟩
  have hloc' : IsLocallyInjective ((f ⁻¹' A ∩ K).domRestrict f) := by
    exact hloc.comp_right
      (g := fun x : {x : E // x ∈ f ⁻¹' A ∩ K} => (⟨x.val, x.property.2⟩ : K))
      (by fun_prop) (fun x y h => Subtype.ext (congrArg (fun z : K => (z : E)) h))
  have hcount (y : M) :
      {x : E | x ∈ f ⁻¹' A ∩ K ∧ f x = y}.encard.toENNReal =
        A.indicator (fun y => {x : E | x ∈ K ∧ f x = y}.encard.toENNReal) y := by
    classical
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      apply congrArg (fun S : Set E => S.encard.toENNReal)
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · exact fun h => ⟨⟨h.2 ▸ hy, h.1⟩, h.2⟩
    · rw [indicator_of_notMem hy]
      have hzero : {x : E | x ∈ f ⁻¹' A ∩ K ∧ f x = y} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hy (h.2 ▸ h.1.1)
      rw [hzero]
      simp
  rw [Measure.map_apply_of_aemeasurable hfw hA, withDensity_apply',
    Measure.restrict_restrict' hK, withDensity_apply _ hA]
  rw [← lintegral_encard_fiber_eq_lintegral_paramDensity g hU hpre
    (inter_subset_right.trans hKU) hf hloc']
  simp_rw [hcount]
  exact lintegral_indicator hA _

/-- An actual source metric equal to the pullback has the same multiplicity
pushforward. The metric equality is only required on the measured source set. -/
theorem map_riemannianVolumeMeasure_restrict_eq_withDensity_encard
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    {f : E → M} {U K : Set E}
    (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U)
    (hloc : IsLocallyInjective (K.domRestrict f))
    (hmetric : ∀ x ∈ K, ∀ v w : E,
      G.inner x v w = g.inner (f x) (mfderiv 𝓘(ℝ, E) I f x v)
        (mfderiv 𝓘(ℝ, E) I f x w)) :
    Measure.map f ((riemannianVolumeMeasure 𝓘(ℝ, E) E G).restrict K) =
      (riemannianVolumeMeasure I M g).withDensity
        (fun y => {x : E | x ∈ K ∧ f x = y}.encard.toENNReal) := by
  have hvol : (riemannianVolumeMeasure 𝓘(ℝ, E) E G).restrict K =
      (modelHaar.restrict K).withDensity (fun x => ENNReal.ofReal (paramDensity g f x)) := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
    exact riemannianVolumeMeasure_eq_lintegral_paramDensity_of_metric_pullback
      g G f (hA.inter hK) (fun x hx => hmetric x hx.2)
  rw [hvol]
  exact map_withDensity_paramDensity_eq_withDensity_encard g hU hK hKU hf hloc

end DifferentialGeometry.Integral.Measure
