/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomFlatChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EmbeddedChartDensity
import RicciFlow.Geometry.Measure.EuclideanVolumeApplication
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Euclidean density of the distinguished conjugate probability on inner regular charts -/
noncomputable section
open Set Filter Function Topology MeasureTheory Manifold DifferentialGeometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Measure
  (riemannianVolumeMeasure_image_eq_of_injective_local_isometry)
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
open SphericalEnd
attribute [local instance 2] borelOf borelSpace_borelOf
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport ν
variable {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (A : E.ZoomAtlas p)

/-- True nonterminal conjugate density in Euclidean slice coordinates, zero off the image. -/
def embeddedDensity {s : (P).times} (j : (P).flow.Slice s → Euc 4) (y : Euc 4) : ℝ := by
  classical
  exact if h : y ∈ range j then nonterminalDensity ordConnected_Iic (P).conjugate
    ⟨s,Classical.choose h⟩ else 0

theorem embeddedDensity_apply {s : (P).times} {j : (P).flow.Slice s → Euc 4} (hj : Injective j)
    (x : (P).flow.Slice s) : embeddedDensity j (j x) =
      nonterminalDensity ordConnected_Iic (P).conjugate ⟨s,x⟩ := by
  have h : j x ∈ range j := mem_range_self x
  simp only [embeddedDensity,dite_eq_left h,hj (Classical.choose_spec h)]

/-- The pushforward of the distinguished probability on an actual regular patch is
its unscaled Lebesgue measure weighted by its smooth, strictly positive heat density. -/
theorem ZoomAtlas.euclidean_measure_restrict_chart (i : A.chartIndex)
    {s : ℝ} (hs : s < 0) (ht : s ∈ interior (A.chart i).lim.times)
    (j : (P).flow.Slice ⟨s, hs.le⟩ → Euc 4) (hj : Isometry j) :
    let χ := j ∘ (A.chart i).lim.slice ⟨s,interior_subset ht⟩
    let Ω := ((P).conjugate.probability ⟨s, hs.le⟩).toMeasure
    (Ω.map j).restrict (range χ) =
      (volume.withDensity (ENNReal.ofReal ∘ embeddedDensity j)).restrict (range χ) := by
  classical
  let φ := (A.chart i).lim
  let st : φ.times := ⟨s,interior_subset ht⟩
  let π := φ.slice st
  let χ := j ∘ π
  let Ω := ((P).conjugate.probability ⟨s, hs.le⟩).toMeasure
  let W := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)
  rcases isEmpty_or_nonempty φ.Carrier with h₀ | hne
  · simp only [range_eq_empty_iff.mpr h₀,Measure.restrict_empty]
  obtain ⟨hd,hg⟩ := A.chart_pullEuclidean i st hs (Classical.choice hne) j hj
  have hπ := φ.isOpenEmbedding_slice_of_leftAccumulation st (isLeftAccumulationTime_Iic hs.le)
  have hχ : MeasurableEmbedding χ :=
    (isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨hj.continuous.comp hπ.continuous,hj.injective.comp hπ.injective,
        hd.isOpenMap⟩).measurableEmbedding
  change (Ω.map j).restrict (range χ) = (_ : Measure (Euc 4)).restrict (range χ)
  rw [← hχ.map_comap,← hχ.map_comap]
  congr 1
  have hv : (volume : Measure (Euc 4)).comap χ = W := by
    ext D hD
    rw [hχ.comap_apply,← riemannianVolumeMeasure_euclideanMetric_apply (χ '' D)]
    exact (riemannianVolumeMeasure_image_eq_of_injective_local_isometry (φ.metric s)
      (euclideanMetric (E := Euc 4)) χ hd hχ.injective (fun x v w => by
        rw [← hg]
        exact localPullMetric_inner _ _ _ x v w) hD).symm
  have hpush : (Ω.map j).comap χ = Ω.comap π := by
    ext D hD
    rw [hχ.comap_apply,Measure.map_apply hj.continuous.measurable
      (hχ.measurableSet_image.mpr hD),hπ.measurableEmbedding.comap_apply]
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x,hx,hj.injective e⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [hpush,comap_weighted_chart hχ,hv]
  have hdens := comap_eq_withDensity_nonterminalDensity ordConnected_Iic (P).conjugate φ
    (s := s) ⟨st.2,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
    (fun hh => hs.not_ge (hh.2 (show (0 : ℝ) ∈ (P).times from mem_Iic.mpr le_rfl)))
  apply hdens.trans
  congr 1
  funext x
  exact congrArg ENNReal.ofReal (embeddedDensity_apply hj.injective (π x)).symm

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
