import Continuation.SignatureVolumeIntegral.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-! Chart Haar null sets pull back to null sets for the original Riemannian volume. -/
noncomputable section
open Bundle Set MeasureTheory TauCeti DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- An almost-everywhere assertion on a model open for the chart basis Haar measure holds
after composition with the chart, almost everywhere for the metric volume on its preimage
inside the chart source. -/
theorem ae_comp_extChartAt_riemannianVolumeMeasure (g : SmoothRiemannianMetric I M) (a : M)
    {V : Set E} (hV : IsOpen V) {P : E → Prop}
    (hP : ∀ᵐ y ∂(Module.finBasis ℝ E).addHaar.restrict V, P y) :
    let χ := extChartAt I a
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict (χ.source ∩ χ ⁻¹' V), P (χ x) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let χ := extChartAt I a
  let U := χ.source ∩ χ ⁻¹' V
  let vol := riemannianVolumeMeasure I M g
  let ν := (Module.finBasis ℝ E).addHaar
  have hU : IsOpen U := (continuousOn_extChartAt (I := I) a).isOpen_inter_preimage
    (isOpen_extChartAt_source a) hV
  have hc : ContinuousOn χ U := (continuousOn_extChartAt (I := I) a).mono inter_subset_left
  have hm : AEMeasurable χ (vol.restrict U) := hc.aemeasurable hU.measurableSet
  have hmap : (vol.restrict U).map χ ≪ ν.restrict V := by
    apply Measure.AbsolutelyContinuous.mk
    intro N hN hn
    rw [Measure.map_apply_of_aemeasurable hm hN, Measure.restrict_apply' hU.measurableSet]
    let A := χ ⁻¹' N ∩ U
    have hA : MeasurableSet A := by
      have hsub : MeasurableSet ((fun x : U => χ x) ⁻¹' N) :=
        (continuousOn_iff_continuous_domRestrict.mp hc).measurable hN
      have heq : (Subtype.val : U → M) '' ((fun x : U => χ x) ⁻¹' N) = A := by
        ext x
        exact ⟨fun ⟨z, hz, he⟩ => he ▸ ⟨hz, z.property⟩, fun hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩
      exact heq ▸ (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr hsub
    have hs : A ⊆ χ.source := fun _ hx => hx.2.1
    have hs' : A ⊆ (chartAt H a).source := by simpa only [χ, extChartAt_source] using hs
    have him : χ '' A ⊆ N ∩ V := by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨hx.1, hx.2.2⟩
    have hn' : ν (N ∩ V) = 0 := by rwa [Measure.restrict_apply hN] at hn
    have hz : ν.restrict (χ '' A) = 0 := Measure.restrict_eq_zero.mpr (measure_mono_null him hn')
    change riemannianVolumeMeasure I M g A = 0
    rw [riemannianVolumeMeasure_eq_riemannianVolume g, riemannianVolume_apply_of_subset hs',
      chartRiemannianVolume_apply a hA, inter_eq_left.mpr hs]
    exact (show (∫⁻ y in χ '' A, ENNReal.ofReal (chartVolumeDensity (I := I) a (χ.symm y)) ∂ν)
      = 0 by rw [hz]; simp)
  exact ae_of_ae_map hm (hP.filter_mono hmap.ae_le)

end Smoothability
