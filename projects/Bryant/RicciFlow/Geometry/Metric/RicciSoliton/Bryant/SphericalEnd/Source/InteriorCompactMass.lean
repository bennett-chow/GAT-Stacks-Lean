/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomBracket
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCompactMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomAtlas

/-! # The original compact Ricci flow probability of a lifted chart core -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)

/-- Image of a fixed core in the original smooth closed manifold at a stage of the atlas. -/
def ZoomAtlas.physicalCore (j : A.chartIndex) (s : ℝ) (L : Set (A.chart j).lim.Carrier)
    (n : ℕ) : Set S.Space := by
  classical
  let K := A.chart j
  exact if hn : s ∈ (K.chart n).times then
    Subtype.val '' ((K.chart n).slice ⟨s,hn⟩ '' (K.toCarrier n '' L)) else ∅

/-- The native physical kernel measure at a second zoom stage. -/
def physicalKernelMeasure (E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν))
    (n : ℕ) (s : ℝ) : Measure S.Space :=
  conjugateKernelMeasure (E.slabSolution n).base.metric (E.zoomKernel n) 0 (E.point n).val s

/-- Exact agreement between the physical pushforward and the supported conjugate row. -/
theorem physicalKernelMeasure_eq_map
    (E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)) (n : ℕ) (s : E.window n) :
    E.physicalKernelMeasure n s = Measure.map Subtype.val
      ((ofConjugateHeatFlowSupport (E.slabMeasure n)).conjugate.probability s).toMeasure := by
  rw [ofConjugateHeatFlowSupport_map_probability]
  exact (((E.slabFlow n).conjugateHeatKernelOfGreatest_probability (E.greatest n)
    (E.point n).val s).trans (E.slab_kernelMeasure n (v := s) (w := ⟨0,(E.greatest n).1⟩)
      s.2.2 (E.point n).val)).symm

/-- The original compact Ricci flow assigns the exact limiting mass to each lifted
compact regular core in the limit along the actual physical atlas subsequence. -/
theorem ZoomAtlas.tendsto_physicalCore_mass (j : A.chartIndex) {s : ℝ}
    (hs : s ∈ interior (A.chart j).lim.times) {L : Set (A.chart j).lim.Carrier}
    (hL : IsCompact L) : Tendsto
      (fun n => E.physicalKernelMeasure (A.index n) s (A.physicalCore j s L n))
      atTop (𝓝 (chartImageMass (ofConjugateHeatFlowSupport ν).conjugate (A.chart j).lim s L)) := by
  let K := A.chart j
  apply (K.tendsto_chartImageMass A.setting hs hL).congr'
  filter_upwards [K.eventually_embedding] with n hn
  have ht : s ∈ (K.chart n).times := hn.1 (interior_subset hs)
  let st : E.window (A.index n) := ⟨s,(K.chart n).times_subset ht⟩
  let m := (ofConjugateHeatFlowSupport (E.slabMeasure (A.index n))).conjugate.probability st
  have he := MeasurableEmbedding.subtype_coe
    (Measure.isClosed_support (μ := ((E.slabMeasure (A.index n)).probability st :
      Measure ((E.slabFlow (A.index n)).Slice st)))).measurableSet
  let D : Set ((ofConjugateHeatFlowSupport (E.slabMeasure (A.index n))).flow.Slice st) :=
    (K.chart n).slice ⟨s,ht⟩ '' (K.toCarrier n '' L)
  have heq := (he.map_apply (μ := m.toMeasure) (Subtype.val '' D)).trans
    (congrArg m.toMeasure (he.injective.preimage_image D))
  dsimp only [D] at heq
  rw [show E.physicalKernelMeasure (A.index n) s = _ from E.physicalKernelMeasure_eq_map _ st]
  have ht' : s ∈ ((A.chart j).chart n).times := ht
  simp only [ZoomAtlas.physicalCore,chartImageMass,dite_eq_left ht,dite_eq_left ht']
  exact heq.symm

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
