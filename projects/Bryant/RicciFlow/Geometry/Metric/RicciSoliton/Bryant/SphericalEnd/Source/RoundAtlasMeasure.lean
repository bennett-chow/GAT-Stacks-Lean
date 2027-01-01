/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundAtlasGaussian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EmbeddedChartDensity

/-! # Exact distinguished measure in the full-measure round atlas domain -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry MeasureTheory Bamler
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open DifferentialGeometry.Geometry.Measure
  (riemannianVolumeMeasure_image_eq_of_injective_local_isometry)
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd PhysicalSourceSlabs
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance 2] borelOf borelSpace_borelOf
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- A spatially round regular chart carries exactly the original nonterminal
density against round volume. This version accepts any regular chart. -/
theorem round_measure_restrict_chart (φ : (P).flow.RegularChart)
    {t : ℝ} (ht : t < 0) (hw : t ∈ interior φ.times)
    (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder)
    (hθ : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (θ x) (θ y)) :
    let st : φ.times := ⟨t,interior_subset hw⟩
    let U := range (θ ∘ φ.slice st)
    let m := @Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
      ((P).conjugate.probability ⟨t,ht.le⟩).toMeasure
    let V := riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩)
    m.restrict U =
      (V.withDensity (ENNReal.ofReal ∘ densityInRoundCoordinates ht θ)).restrict U := by
  classical
  let : MeasurableSpace RoundCylinder := borel RoundCylinder
  let : BorelSpace RoundCylinder := ⟨rfl⟩
  let st : φ.times := ⟨t,interior_subset hw⟩
  let π := φ.slice st
  let χ := θ ∘ π
  let Ω := ((P).conjugate.probability ⟨t,ht.le⟩).toMeasure
  let vol := riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩)
  let W := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)
  let ρ := ENNReal.ofReal ∘ densityInRoundCoordinates ht θ
  have hθo := round_slice_isOpenEmbedding ⟨t,ht⟩ θ hθ
  have hπo := φ.isOpenEmbedding_slice_of_leftAccumulation st (isLeftAccumulationTime_Iic ht.le)
  have hχm : MeasurableEmbedding χ := (hθo.comp hπo).measurableEmbedding
  change (Ω.map θ).restrict (range χ) = (vol.withDensity ρ).restrict (range χ)
  rw [← hχm.map_comap,← hχm.map_comap]
  congr 1
  have hvol : vol.comap χ = W := by
    ext A hA
    rw [hχm.comap_apply]
    rcases isEmpty_or_nonempty φ.Carrier with hE | hne
    · have hA0 : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ => hE.false x
      simp only [hA0,image_empty,measure_empty]
    obtain ⟨_,hχ,hinner⟩ := regularChart_round_slice φ st ht θ hθ (Classical.choice hne)
    exact (riemannianVolumeMeasure_image_eq_of_injective_local_isometry
      (φ.metric t) (cylinderSliceMetric ⟨t,ht⟩) χ hχ hχm.injective
      (fun y v w => (hinner y v w).symm) hA).symm
  have heq : (Ω.map θ).comap χ = Ω.comap π := by
    ext A hA
    rw [hχm.comap_apply,Measure.map_apply hθo.continuous.measurable
      (hχm.measurableSet_image.mpr hA),hπo.measurableEmbedding.comap_apply]
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,θ.injective he⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [heq,comap_weighted_chart hχm,hvol]
  have hden := comap_eq_withDensity_nonterminalDensity ordConnected_Iic (P).conjugate φ
    (s := t) ⟨st.2, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hw)⟩
    (fun hg => ht.not_ge (hg.2 (show (0 : ℝ) ∈ (P).times from mem_Iic.mpr le_rfl)))
  apply hden.trans
  congr 1
  funext y
  change ENNReal.ofReal _ = ENNReal.ofReal (nonterminalDensity _ (P).conjugate
    ⟨⟨t,ht.le⟩,θ.symm (χ y)⟩)
  have hid : θ.symm (χ y) = φ.slice st y := θ.symm_apply_apply _
  rw [hid]
  rfl

/-- The distinguished law on the whole round slice is exactly the round volume restricted
to the full-measure open atlas union and weighted by its true density. -/
theorem EntropyFlatTangent.ae_round_slice_measure_eq
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    (hfull : D.HasFullKernelMeasure) :
    ∀ᵐ t : ℝ, ∀ (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (θ x) (θ y)) →
      let U := ⋃ j, D.roundChartImage ht θ j
      let V := riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩)
      @Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
        ((P).conjugate.probability ⟨t,ht.le⟩).toMeasure =
        (V.restrict U).withDensity (ENNReal.ofReal ∘ densityInRoundCoordinates ht θ) := by
  classical
  let := D.countable
  filter_upwards [D.ae_round_chart_domain hfull] with t h
  intro ht θ hθ
  let : MeasurableSpace RoundCylinder := borel RoundCylinder
  let : BorelSpace RoundCylinder := ⟨rfl⟩
  obtain ⟨hinter,hopen,hcover⟩ := h ht θ hθ
  let U := D.roundChartImage ht θ
  let V := riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩)
  let m := ((P).conjugate.probability ⟨t,ht.le⟩).toMeasure.map θ
  let ρ := ENNReal.ofReal ∘ densityInRoundCoordinates ht θ
  have hall : m.restrict (⋃ j,U j) = (V.withDensity ρ).restrict (⋃ j,U j) := by
    apply Measure.restrict_iUnion_congr.mpr
    intro j
    let φ := (D.chart j).lim
    by_cases hw : t ∈ φ.times
    · rw [show U j = range (θ ∘ φ.slice ⟨t,hw⟩) from dite_eq_left hw]
      exact round_measure_restrict_chart φ ht (hinter j hw) θ hθ
    · rw [show U j = ∅ from dite_eq_right hw]
      simp only [Measure.restrict_empty]
  change m = (V.restrict (⋃ j,U j)).withDensity ρ
  calc
    m = m.restrict (⋃ j,U j) := (Measure.restrict_eq_self_of_ae_mem hcover).symm
    _ = (V.withDensity ρ).restrict (⋃ j,U j) := hall
    _ = _ := restrict_withDensity (isOpen_iUnion hopen).measurableSet ρ

end BryantBlueprint
