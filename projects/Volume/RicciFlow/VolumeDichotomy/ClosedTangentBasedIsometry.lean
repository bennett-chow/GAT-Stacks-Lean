/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentBasedMeasures
import RicciFlow.Bamler.MetricFlow.PairIsometry

/-! # The actual AE pair isometry for interior tangent source normalization -/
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

/-- Shifting the actual full interior past then basing/scaling is isometric
to basing the original pair at the same original point then using the
physical shift −c²b. Every original transition and distinguished measure
is retained; the common domain is all negative actual times. -/
def closedInteriorBasedPairIsometry :
    AEIsometry (closedInteriorTangentFamily Q full hb z c)
      (closedOriginalTangentFamily Q full hb z c) := by
  let F := closedLimitInteriorPast Q full hb
  let L := closedInteriorTangentFamily Q full hb z c
  let R := closedOriginalTangentFamily Q full hb z c
  let ls := closedInteriorBasedTime Q full hb z c
  let rs := closedOriginalBasedTime Q full hb z c
  let e := closedInteriorBasedSliceIsometry Q full hb z c
  have hL : L.times = Iio (0 : ℝ) := Set.ext fun s =>
    closedInteriorTangentFamily_mem_times Q full hb z c
  have hR : R.times = Iio (0 : ℝ) := Set.ext fun s =>
    closedOriginalTangentFamily_mem_times Q full hb z c
  have hf (s : Iio (0 : ℝ)) : Measurable
      (fun y : L.flow.Slice (ls s) => y.val.val) :=
    (F.supportFlow_measurableEmbedding (closedInteriorOldTime Q full hb z c s)).measurable.comp
      (ScaledMetric.measurableEquiv c
        (F.supportFlow.Slice (closedInteriorOldTime Q full hb z c s))).symm.measurable
  have ecoord (s : Iio (0 : ℝ)) :
      (fun y : R.flow.Slice (rs s) => y.val.val) ∘ e s =
        Q.flow.sliceCongr (closedInteriorBased_clock_eq Q full hb z c s) ∘
          (fun y : L.flow.Slice (ls s) => y.val.val) :=
    funext (closedInteriorBasedSliceIsometry_coordinates Q full hb z c s)
  refine {
    times := Iio (0 : ℝ)
    subset_left := fun _ hs => (closedInteriorTangentFamily_mem_times Q full hb z c).mpr hs
    subset_right := fun _ hs => (closedOriginalTangentFamily_mem_times Q full hb z c).mpr hs
    null_left := by rw [hL]; simp
    null_right := by rw [hR]; simp
    iso := { slice := e, map_kernel := ?_ }
    map_probability := ?_ }
  · intro s t hst x
    apply (closedOriginalBased_forget_measurableEmbedding Q full hb z c s).map_injective
    change ((L.flow.kernel (ls s) (ls t) hst x).map (e s)).map
      (fun y : R.flow.Slice (rs s) => y.val.val) =
      (R.flow.kernel (rs s) (rs t) hst (e t x)).map (fun y => y.val.val)
    rw [Measure.map_map
      (closedOriginalBased_forget_measurableEmbedding Q full hb z c s).measurable
      (e s).continuous.measurable,ecoord s]
    rw [← Measure.map_map
      (Q.flow.sliceCongr (closedInteriorBased_clock_eq Q full hb z c s)).continuous.measurable
      (hf s)]
    rw [rescaledPointedPair_map_kernel]
    change (Q.flow.kernel (closedInteriorPhysicalTime Q full hb z c s)
      (closedInteriorPhysicalTime Q full hb z c t) _ x.val.val).map
        (Q.flow.sliceCongr (closedInteriorBased_clock_eq Q full hb z c s)) = _
    rw [map_sliceCongr_kernel Q.flow (closedInteriorBased_clock_eq Q full hb z c s)
      (closedInteriorBased_clock_eq Q full hb z c t)]
    rw [closedOriginalBased_map_kernel,
      closedInteriorBasedSliceIsometry_coordinates]
  · intro s
    apply (closedOriginalBased_forget_measurableEmbedding Q full hb z c s).map_injective
    change (((L.conjugate.probability (ls s)).toMeasure).map (e s)).map
      (fun y : R.flow.Slice (rs s) => y.val.val) =
      ((R.conjugate.probability (rs s)).toMeasure).map (fun y => y.val.val)
    rw [Measure.map_map
      (closedOriginalBased_forget_measurableEmbedding Q full hb z c s).measurable
      (e s).continuous.measurable,ecoord s]
    rw [← Measure.map_map
      (Q.flow.sliceCongr (closedInteriorBased_clock_eq Q full hb z c s)).continuous.measurable
      (hf s)]
    rw [rescaledPointedPair_map_probability]
    change (Q.flow.kernel (closedInteriorPhysicalTime Q full hb z c s)
      (closedInteriorBasedPole Q full hb z) _ z).map
        (Q.flow.sliceCongr (closedInteriorBased_clock_eq Q full hb z c s)) = _
    rw [map_sliceCongr_kernel Q.flow (closedInteriorBased_clock_eq Q full hb z c s) rfl]
    exact (closedOriginalBased_map_probability Q full hb z c s).symm

end RicciFlow.VolumeDichotomy
