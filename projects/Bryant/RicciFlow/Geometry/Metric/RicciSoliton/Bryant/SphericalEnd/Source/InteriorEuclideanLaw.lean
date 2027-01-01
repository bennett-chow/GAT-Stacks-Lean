/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEuclideanMeasure
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCompactCores

/-! # The actual Euclidean heat law of an inner tangent at a typical time -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

/-- For any isometric Euclidean embedding at a good time, the image of the regular
interior chart union is open. The entire pushed-forward distinguished probability equals
Lebesgue measure weighted by the zero extension of the genuine chart density on that union. -/
theorem ZoomAtlas.ae_euclidean_law (hc : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ (hs : s ∈ (P).times), s < 0 →
      ∀ (j : (P).flow.Slice ⟨s,hs⟩ → Euc 4), Isometry j →
        let U := j '' A.interiorChartDomain ⟨s,hs⟩
        IsOpen U ∧ (((P).conjugate.probability ⟨s,hs⟩).toMeasure.map j) =
          volume.withDensity (U.indicator (ENNReal.ofReal ∘ embeddedDensity j)) := by
  classical
  let := A.countable
  filter_upwards [A.ae_full_interior_chart_domain hc] with s hall
  intro hs hs₀ j hj
  let u : (P).times := ⟨s,hs⟩
  let ι := {i : A.chartIndex // s ∈ interior (A.chart i).lim.times}
  let φ := fun i : ι => (A.chart i.val).lim
  let χ (i : ι) : (φ i).Carrier → Euc 4 := j ∘ (φ i).slice ⟨s,interior_subset i.2⟩
  let D (i : ι) := range (χ i)
  let U := j '' A.interiorChartDomain u
  let m := ((P).conjugate.probability u).toMeasure.map j
  let v := ENNReal.ofReal ∘ embeddedDensity j
  have hU : U = ⋃ i, D i := by
    change j '' (⋃ i : ι, _) = _
    rw [image_iUnion]
    apply iUnion_congr
    intro i
    exact (range_comp j _).symm
  have hO (i : ι) : IsOpen (D i) := by
    rcases isEmpty_or_nonempty (φ i).Carrier with h | hn
    · simpa only [D,range_eq_empty_iff.mpr h] using (isOpen_empty : IsOpen (∅ : Set (Euc 4)))
    obtain ⟨hd,_⟩ := A.chart_pullEuclidean i.val ⟨s,interior_subset i.2⟩ hs₀
      (Classical.choice hn) j hj
    exact hd.isOpen_range
  have hopen : IsOpen U := hU ▸ isOpen_iUnion hO
  have hm : ∀ᵐ y ∂m, y ∈ U := by
    apply (ae_map_iff hj.continuous.measurable.aemeasurable hopen.measurableSet).mpr
    exact (hall hs hs₀).mono fun x hx => mem_image_of_mem j hx
  have heq : m.restrict U = (volume.withDensity v).restrict U := by
    rw [hU,Measure.restrict_iUnion_congr]
    intro i
    exact A.euclidean_measure_restrict_chart i.val hs₀ i.2 j hj
  refine ⟨hopen,?_⟩
  change m = volume.withDensity (U.indicator v)
  rw [withDensity_indicator hopen.measurableSet,← restrict_withDensity hopen.measurableSet,← heq]
  exact (Measure.restrict_eq_self_of_ae_mem hm).symm

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
