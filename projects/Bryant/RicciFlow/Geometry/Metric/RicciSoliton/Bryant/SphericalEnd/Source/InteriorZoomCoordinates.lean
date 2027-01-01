/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomSolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalIsometry
import RicciFlow.Bamler.MetricFlow.SupportPastRegularChart
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness

/-! # The full physical slices and heat rows in the infinitesimal tangent correspondence -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)
local notation "P" i => ofConjugateHeatFlowSupport (B.measures (E.index i))

/-- The actual finite member of the diagonal's measured correspondence. -/
abbrev stage (i : ℕ) := (B.originalPolePast (E.index i) (E.time_mem i) (E.point i)).shiftRescale
  t (E.scale i)

abbrev originalTime (i : ℕ) (v : (E.stage i).times) :=
  (P i).flow.pointedPhysicalTime ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) v

theorem originalTime_val (i : ℕ) (v : (E.stage i).times) :
    (E.originalTime i v : ℝ) = t + (v : ℝ)/(E.scale i : ℝ)^2 := by
  change ((v : ℝ) - -((E.scale i : ℝ)^2*t))/(E.scale i : ℝ)^2 = _
  field_simp [(E.scale_pos i).ne']
  ring

private abbrev physicalProjection (i : ℕ) (v : (E.stage i).times) :=
  (P i).flow.pointedPhysicalPoint ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) v

/-- The original spatial point on the compact manifold underneath both heat supports. -/
def coordinate (i : ℕ) (v : (E.stage i).times) (x : (E.stage i).flow.Slice v) : S.Space :=
  (E.physicalProjection i v x).val

theorem measurable_coordinate (i : ℕ) (v : (E.stage i).times) : Measurable (E.coordinate i v) :=
  ((B.measures _).restrictSupport_measurableEmbedding (E.originalTime i v)).measurable.comp
    ((P i).flow.measurable_pointedPhysicalPoint ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) v)

/-- Undoing the two support inclusions loses no spatial points at strictly earlier actual times. -/
theorem surjective_coordinate (i : ℕ) (v : (E.stage i).times) : Surjective (E.coordinate i v) := by
  let s := E.originalTime i v
  have hp : (s : ℝ) < t :=
    (P i).flow.pointedPhysicalTime_lt_pole ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) v
  have hs : (s : ℝ) < 0 := hp.trans_le (E.time_mem i).2
  have hproj := (P i).flow.surjective_pointedPhysicalPoint ⟨t,E.time_mem i⟩ (E.point i)
    (E.scale i) v ((P i).sliceSupport_eq_univ _)
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let e := ricciFlowHeatKernelSupportPastIsometry ordConnected_Ioc (B.ricci _) (B.rescaled _)
    (greatest (E.index i))
    ((S.coords (R.physicalPoleTime (B.index (E.index i)))).symm
      (R.physicalPole (B.index (E.index i))))
  have hsurj : Surjective (fun y : (P i).flow.Slice s => (y.val : S.Space)) :=
    (e.slice ⟨s,s.2,hs⟩).surjective
  exact hsurj.comp hproj

/-- Each actual slice distance is exactly the distance of the physical zoomed Ricci tensor. -/
theorem coordinate_edist (i : ℕ) (v : (E.stage i).times) (x y : (E.stage i).flow.Slice v) :
    edist x y = riemannianEDistOf ((E.zoomSolution i).base.metric v)
      (E.coordinate i v x) (E.coordinate i v y) := by
  have h := (P i).flow.edist_pointedPhysicalPoint ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) v x y
  change edist x y = (E.scale i : ℝ≥0∞) * riemannianEDistOf
    ((B.originalSolution (E.index i)).base.metric (E.originalTime i v))
    (E.coordinate i v x) (E.coordinate i v y) at h
  rw [E.originalTime_val] at h
  change edist x y = riemannianEDistOf
    (scaleMetric ((E.scale i : ℝ)^2) (sq_pos_of_pos (E.scale_pos i))
    ((B.originalSolution (E.index i)).base.metric (t+(v:ℝ)/(E.scale i : ℝ)^2))) _ _
  rw [edistOf_scale, Real.sqrt_sq (E.scale_pos i).le, ENNReal.ofReal_coe_nnreal]
  exact h

/-- The slice identification carries every transition measure to the density of the
same rescaled Riemannian Ricci solution, including the diagonal transition. -/
theorem map_coordinate_kernel (i : ℕ) {v w : (E.stage i).times} (h : v ≤ w)
    (x : (E.stage i).flow.Slice w) :
    ((E.stage i).flow.kernel v w h x).map (E.coordinate i v) =
      conjugateKernelMeasure (E.zoomSolution i).base.metric (E.zoomKernel i) w
        (E.coordinate i w x) v := by
  let j := E.index i
  let π := E.physicalProjection i v
  let s := E.originalTime i v
  let b := E.originalTime i w
  let z := E.physicalProjection i w x
  have hp := (P i).flow.measurable_pointedPhysicalPoint ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) v
  have hm := Measure.map_map (μ := (E.stage i).flow.kernel v w h x)
    ((B.measures j).restrictSupport_measurableEmbedding s).measurable hp
  have hproj := (P i).flow.map_pointedPhysicalPoint_kernel ⟨t,E.time_mem i⟩
    (E.point i) (E.scale i) h x
  have hle : s ≤ b := (P i).flow.pointedPhysicalTime_le ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) h
  have hrow := (B.measures j).restrictSupport_map_kernel s b hle z
  have hraw := (congrArg (Measure.map (fun y : (P i).flow.Slice s => (y.val : S.Space)))
    hproj).trans (hrow.trans (B.flow_kernel j (v := s) (w := b) hle z.val))
  apply (hm.symm.trans hraw).trans
  have he := conjugateKernelMeasure_rescaled (B.originalSolution j).base.metric
    (B.normalizedKernel j)
    _ (sq_pos_of_pos (E.scale_pos i)) t (v : ℝ) (w : ℝ) h (E.coordinate i w x)
  exact (congrArg₂ (fun a b : ℝ => conjugateKernelMeasure (B.originalSolution j).base.metric
    (B.normalizedKernel j) b (E.coordinate i w x) a) (E.originalTime_val i v)
      (E.originalTime_val i w)).trans he.symm

/-- The distinguished measure is the conjugate heat row at the actual marked physical pole. -/
theorem map_coordinate_probability (i : ℕ) (v : (E.stage i).times) :
    ((E.stage i).conjugate.probability v).toMeasure.map (E.coordinate i v) =
      conjugateKernelMeasure (E.zoomSolution i).base.metric (E.zoomKernel i) 0
        (E.point i).val v := by
  let j := E.index i
  let s := E.originalTime i v
  have hp := (P i).flow.measurable_pointedPhysicalPoint ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) v
  have hm := Measure.map_map (μ := ((E.stage i).conjugate.probability v).toMeasure)
    ((B.measures j).restrictSupport_measurableEmbedding s).measurable hp
  have hproj := (P i).flow.map_pointedPhysicalPoint_probability ⟨t,E.time_mem i⟩
    (E.point i) (E.scale i) v
  have hlt : (s : ℝ) < t :=
    (P i).flow.pointedPhysicalTime_lt_pole ⟨t,E.time_mem i⟩ (E.point i) (E.scale i) v
  have hrow := (B.measures j).restrictSupport_map_kernel s ⟨t,E.time_mem i⟩ hlt.le (E.point i)
  have hraw := (congrArg (Measure.map (fun y : (P i).flow.Slice s => (y.val : S.Space)))
    hproj).trans (hrow.trans (B.flow_kernel j (v := s) (w := ⟨t,E.time_mem i⟩)
      hlt.le (E.point i).val))
  apply (hm.symm.trans hraw).trans
  have hv : (v : ℝ) ≤ 0 := by
    have hv' : t + (v : ℝ)/(E.scale i : ℝ)^2 < t := (E.originalTime_val i v) ▸ hlt
    by_contra! hp
    linarith only [hv', div_pos hp (sq_pos_of_pos (E.scale_pos i))]
  have he := conjugateKernelMeasure_rescaled (B.originalSolution j).base.metric
    (B.normalizedKernel j)
    _ (sq_pos_of_pos (E.scale_pos i)) t (v : ℝ) 0 hv (E.point i).val
  simp only [zero_div, add_zero] at he
  exact (congrArg (fun a : ℝ => conjugateKernelMeasure (B.originalSolution j).base.metric
    (B.normalizedKernel j) t (E.point i).val a) (E.originalTime_val i v)).trans he.symm

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
