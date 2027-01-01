/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentBasedSlices

/-! # Exact original rows of the original-clock tangent family -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
private local instance {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) :
    BorelSpace (F.Slice t) := F.borelSpace t
variable {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (hb : b < h)
  (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
  (c : ℝ≥0) [NeZero c]

/-- The full original-coordinate map is a measurable embedding. -/
theorem closedOriginalBased_forget_measurableEmbedding (s : Iio (0 : ℝ)) :
    MeasurableEmbedding (fun y : (closedOriginalTangentFamily Q full hb z c).flow.Slice
      (closedOriginalBasedTime Q full hb z c s) => y.val.val) :=
  (Q.flow.supportFlow_measurableEmbedding (closedOriginalOldTime Q full hb z c s)).comp
    (ScaledMetric.measurableEquiv c
      (Q.flow.supportFlow.Slice (closedOriginalOldTime Q full hb z c s))).symm.measurableEmbedding

/-- The distinguished measure uses the original chosen pole and physical time. -/
theorem closedOriginalBased_map_probability (s : Iio (0 : ℝ)) :
    (((closedOriginalTangentFamily Q full hb z c).conjugate.probability
      (closedOriginalBasedTime Q full hb z c s)).toMeasure).map (fun y => y.val.val) =
      Q.flow.kernel (closedOriginalOldTime Q full hb z c s)
        (closedInteriorBasedPole Q full hb z)
        (le_of_lt (parabolicPreTime (closedOriginalBasedTime Q full hb z c s)).2.2) z := by
  let P := Q.pointedPast (closedInteriorBasedPole Q full hb z) z
  let s' := closedOriginalBasedTime Q full hb z c s
  have hm : ((P.parabolicRescale c (-((c : ℝ)^2*b))).conjugate.probability s').toMeasure =
      ((P.conjugate.probability (parabolicPreTime s')).toMeasure).map ScaledMetric.mk := by
    exact congrArg ProbabilityMeasure.toMeasure
      (MetricFlowPair.parabolicRescale_probability P c (-((c : ℝ)^2*b)) s')
  have hf := (closedOriginalBased_forget_measurableEmbedding Q full hb z c s).measurable
  calc
    _ = (((P.conjugate.probability (parabolicPreTime s')).toMeasure).map ScaledMetric.mk).map
        (fun y => y.val.val) := congrArg (Measure.map (fun y => y.val.val)) hm
    _ = ((P.conjugate.probability (parabolicPreTime s')).toMeasure).map Subtype.val := by
      simpa only [Function.comp_def] using! (Measure.map_map hf ScaledMetric.measurable_mk)
    _ = _ := Q.map_pointedPast_probability (closedInteriorBasedPole Q full hb z) z
      (parabolicPreTime s')

/-- Every transition row retains the original two actual physical times. -/
theorem closedOriginalBased_map_kernel (s t : Iio (0 : ℝ)) (hst : s ≤ t)
    (x : (closedOriginalTangentFamily Q full hb z c).flow.Slice
      (closedOriginalBasedTime Q full hb z c t)) :
    ((closedOriginalTangentFamily Q full hb z c).flow.kernel
      (closedOriginalBasedTime Q full hb z c s) (closedOriginalBasedTime Q full hb z c t)
      hst x).map (fun y => y.val.val) =
        Q.flow.kernel (closedOriginalOldTime Q full hb z c s)
          (closedOriginalOldTime Q full hb z c t)
          (parabolicPreTime_le_iff.mpr hst) x.val.val := by
  let P := Q.pointedPast (closedInteriorBasedPole Q full hb z) z
  let s' := closedOriginalBasedTime Q full hb z c s
  let t' := closedOriginalBasedTime Q full hb z c t
  have hst' : s' ≤ t' := hst
  have hm := P.flow.map_symm_parabolicRescale_kernel c (-((c : ℝ)^2*b))
    (s' := s') (t' := t') hst' x
  have hf := (Q.flow.supportFlow_measurableEmbedding
    (closedOriginalOldTime Q full hb z c s)).measurable
  have hcomp := Measure.map_map hf ScaledMetric.measurable_val
    (μ := (closedOriginalTangentFamily Q full hb z c).flow.kernel
      (closedOriginalBasedTime Q full hb z c s) (closedOriginalBasedTime Q full hb z c t) hst x)
  exact hcomp.symm.trans
    ((congrArg (Measure.map Subtype.val) hm).trans (Q.flow.supportFlow_map_kernel _ _ _ x.val))

end RicciFlow.VolumeDichotomy
