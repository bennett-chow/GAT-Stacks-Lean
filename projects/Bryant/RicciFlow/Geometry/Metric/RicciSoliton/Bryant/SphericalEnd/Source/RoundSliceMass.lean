/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundDensityBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MeasureChartDomination
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundAtlasDomain

/-! # Global round volume domination of the distinguished tangent measure -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry MeasureTheory Bamler
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff ProbabilityTheory
universe u
namespace BryantBlueprint
open SphericalEnd PhysicalSourceSlabs
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance 2] borelOf borelSpace_borelOf
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ

/-- For almost every negative time, each isometric identification of the
supported measured round slice has a distinguished transition measure
dominated on the whole cylinder by the same entropy-normalized volume.
This includes Borel sets meeting the exceptional chart locus. -/
theorem EntropyFlatTangent.ae_round_slice_measure_le
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    (hfull : D.HasFullKernelMeasure)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hQ : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (P)) :
    ∀ᵐ t : ℝ, ∀ (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (θ x) (θ y)) →
      @Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
        ((P).conjugate.probability ⟨t, ht.le⟩).toMeasure ≤
        ENNReal.ofReal (roundDensityCeiling E.entropy t) •
          riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t, ht⟩) := by
  classical
  let := D.countable
  filter_upwards [D.ae_round_chart_domain hfull] with t h
  intro ht θ hθ
  let : MeasurableSpace RoundCylinder := borel RoundCylinder
  let : BorelSpace RoundCylinder := ⟨rfl⟩
  let u : (P).times := ⟨t, ht.le⟩
  let Ω := ((P).conjugate.probability u).toMeasure
  let φ := fun j => (D.chart j).lim
  let U := D.roundChartImage ht θ
  have hθo := round_slice_isOpenEmbedding ⟨t,ht⟩ θ hθ
  have hθm := hθo.continuous.measurable
  have hacc := isLeftAccumulationTime_Iic ht.le
  obtain ⟨hinter,hopen,hcover⟩ := h ht θ hθ
  apply measure_le_of_full_chart_cover (Ω.map θ) _ U (fun j => (hopen j).measurableSet) hcover
  intro j V hV hsub
  by_cases hj : t ∈ (φ j).times
  · let χ := θ ∘ (φ j).slice ⟨t,hj⟩
    have hJ := hinter j hj
    have hχo := hθo.comp ((φ j).isOpenEmbedding_slice_of_leftAccumulation ⟨t,hj⟩ hacc)
    let W := χ ⁻¹' V
    have hw : MeasurableSet W := hχo.continuous.measurable hV
    have hχ : χ '' W = V := by
      apply Set.image_preimage_eq_of_subset
      exact (show U j = range χ from dite_eq_left hj) ▸ hsub
    have hpre : θ ⁻¹' V = (φ j).slice ⟨t,hj⟩ '' W := by
      rw [← hχ]
      change θ ⁻¹' ((θ ∘ (φ j).slice ⟨t,hj⟩) '' W) = _
      ext y
      constructor
      · rintro ⟨z,hz,heq⟩
        exact ⟨z,hz,θ.injective heq⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,hz,rfl⟩
    rw [Measure.map_apply hθm hV, hpre]
    have h := E.round_chart_measure_le B D.strictMono D.setting (D.chart j) hJ ht hQ e θ hθ W hw
    change Ω ((φ j).slice ⟨t,hj⟩ '' W) ≤ ENNReal.ofReal (roundDensityCeiling E.entropy t) *
      riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩) (χ '' W) at h
    rw [hχ] at h
    exact h
  · have hV0 : V = ∅ := subset_empty_iff.mp ((show U j = ∅ from dite_eq_right hj) ▸ hsub)
    simp [hV0]


/-- Every later pole has an absolutely continuous earlier law in the round
Riemannian volume, with a single exceptional time set for all such poles. -/
theorem EntropyFlatTangent.ae_round_slice_kernel_absolutelyContinuous
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    (hfull : D.HasFullKernelMeasure)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hQ : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (P)) :
    ∀ᵐ t : ℝ, ∀ (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (θ x) (θ y)) →
      ∀ (s : (P).times) (x : (P).flow.Slice s) (hts : (⟨t, ht.le⟩ : (P).times) < s),
        @Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
          ((P).flow.kernel ⟨t, ht.le⟩ s hts.le x) ≪
            riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t, ht⟩) := by
  filter_upwards [E.ae_round_slice_measure_le B D hfull hQ e] with t h
  intro ht θ hθ s x hts
  let : MeasurableSpace RoundCylinder := borel RoundCylinder
  let : BorelSpace RoundCylinder := ⟨rfl⟩
  let u : (P).times := ⟨t, ht.le⟩
  let vol := riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t, ht⟩)
  have hr : (P).flow.kernel u s hts.le x ≪ ((P).conjugate.probability u).toMeasure := by
    rw [(P).conjugate.reproduction u s hts.le]
    exact Measure.absolutelyContinuous_comp_of_forall_dominating_rows _ _
      (fun y => (P).flow.kernel_absolutelyContinuous u s hts x y)
  have hμ := Measure.absolutelyContinuous_of_le (h ht θ hθ)
  exact ((hr.map (round_slice_isOpenEmbedding ⟨t, ht⟩ θ hθ).continuous.measurable).trans hμ).trans
    ((Measure.AbsolutelyContinuous.refl vol).smul_left _)

end BryantBlueprint
