/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRegularSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PositiveRadiusRegularSlices

/-! # The full-measure open chart union in a physical round slice -/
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
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ

/-- A metric identification with the round length metric preserves the ordinary
manifold topology, including the product sphere and line Borel sets. -/
theorem round_slice_isOpenEmbedding {X : Type*} [EMetricSpace X] (t : Iio (0 : ℝ))
    (θ : X ≃ RoundCylinder) (hθ : ∀ x y, edist x y = cylinderSliceEDist t (θ x) (θ y)) :
    Topology.IsOpenEmbedding θ := by
  let : ConnectedSpace RoundLink := by
    apply isConnected_iff_connectedSpace.mp
    apply isConnected_sphere
    · rw [← Module.finrank_eq_rank]
      simp [Euc]
    · norm_num
  let m := SmoothRiemannianMetric.toPseudoMetricSpace (cylinderSliceMetric t)
  let : PseudoEMetricSpace RoundCylinder := m.toPseudoEMetricSpace
  let j : X ≃ᵢ RoundCylinder := ⟨θ,fun x y => (hθ x y).symm⟩
  exact j.toHomeomorph.isOpenEmbedding

namespace PhysicalSourceSlabs.RadiusAtlas
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)

/-- Image in a single geometric cylinder of a particular chart at the given time. -/
def roundChartImage {t : ℝ} (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder)
    (j : D.chartIndex) : Set RoundCylinder := by
  classical
  let φ := (D.chart j).lim
  exact dite (t ∈ φ.times)
    (fun hj : t ∈ φ.times => range (fun x : φ.Carrier => θ (φ.slice ⟨t,hj⟩ x)))
    (fun _ => ∅)

/-- A single full-measure set of times works simultaneously for all the round coordinates
and all atlas charts. The union is open and has full distinguished measure. -/
theorem ae_round_chart_domain (hfull : D.HasFullKernelMeasure) :
    ∀ᵐ t : ℝ, ∀ (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (θ x) (θ y)) →
      (∀ j, t ∈ (D.chart j).lim.times → t ∈ interior (D.chart j).lim.times) ∧
      (∀ j, IsOpen (D.roundChartImage ht θ j)) ∧
      ∀ᵐ y ∂(@Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
        ((P).conjugate.probability ⟨t, ht.le⟩).toMeasure), y ∈ ⋃ j, D.roundChartImage ht θ j := by
  classical
  let := D.countable
  have good (j : D.chartIndex) : ∀ᵐ t : ℝ, t ∉ frontier (D.chart j).lim.times := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (convex_iff_ordConnected.mpr (D.chart j).lim.ordConnected_times).addHaar_frontier volume
  filter_upwards [hfull,ae_all_iff.mpr good] with t hc hg
  intro ht θ hθ
  let : MeasurableSpace RoundCylinder := borel RoundCylinder
  let : BorelSpace RoundCylinder := ⟨rfl⟩
  let u : (P).times := ⟨t, ht.le⟩
  let v : (P).times := ⟨0, mem_Iic.mpr le_rfl⟩
  have huv : u < v := ht
  let Ω := ((P).conjugate.probability u).toMeasure
  let φ := fun j => (D.chart j).lim
  let U := D.roundChartImage ht θ
  have hθo := round_slice_isOpenEmbedding ⟨t, ht⟩ θ hθ
  have hθm : Measurable θ := hθo.continuous.measurable
  have hacc := isLeftAccumulationTime_Iic ht.le
  have hopen (j : D.chartIndex) : IsOpen (U j) := by
    by_cases hj : t ∈ (φ j).times
    · rw [show U j = range (θ ∘ (φ j).slice ⟨t,hj⟩) from dite_eq_left hj]
      exact (hθo.comp ((φ j).isOpenEmbedding_slice_of_leftAccumulation ⟨t,hj⟩ hacc)).isOpen_range
    · rw [show U j = ∅ from dite_eq_right hj]
      exact isOpen_empty
  refine ⟨fun j hj => ?_,hopen,?_⟩
  · by_contra h
    exact hg j ⟨subset_closure hj,h⟩
  · let A := θ ⁻¹' (⋃ j, U j)ᶜ
    have hA : MeasurableSet A :=
      (MeasurableSet.iUnion (fun j => (hopen j).measurableSet)).compl.preimage hθm
    have hbad (x : (P).flow.Slice v) : (P).flow.kernel u v huv.le x A = 0 := by
      apply measure_mono_null _ (hc u.2 ht v x huv)
      intro y hy hgood
      obtain ⟨j, ⟨z, w⟩, hzw⟩ := mem_iUnion.mp hgood
      have hw : (w : ℝ) = t := congrArg (fun z : (P).flow.SpaceTime => (z.time : ℝ)) hzw
      have hw' : t ∈ (φ j).times := hw ▸ w.2
      apply hy
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      rw [show U j = range (θ ∘ (φ j).slice ⟨t,hw'⟩) from dite_eq_left hw']
      refine ⟨z,?_⟩
      apply congrArg θ
      cases w with
      | mk w hwmem =>
        change w = t at hw
        subst w
        exact eq_of_heq (MetricFlow.SpaceTime.mk.inj hzw).2
    rw [ae_iff]
    change (Ω.map θ) (⋃ j, U j)ᶜ = 0
    rw [Measure.map_apply hθm (MeasurableSet.iUnion (fun j => (hopen j).measurableSet)).compl]
    change Ω A = 0
    rw [show Ω = (P).flow.kernel u v huv.le ∘ₘ ((P).conjugate.probability v).toMeasure from
      (P).conjugate.reproduction u v huv.le,
      Measure.bind_apply hA ((P).flow.kernel u v huv.le).aemeasurable]
    simp only [hbad, lintegral_zero]

end PhysicalSourceSlabs.RadiusAtlas
end BryantBlueprint
