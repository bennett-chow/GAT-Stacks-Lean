/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairRescalingDistance
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry

/-! # Measured pair isometries on repeated parabolic blowdowns -/
noncomputable section
open Set Function MeasureTheory
open scoped NNReal ENNReal
namespace Bamler.MetricFlowPair
open MetricFlow
universe u
variable {I J K : Set ℝ}

/-- Restrict an existing measured isometry to any common ambient window. -/
def AEIsometry.onCommonWindow {P : MetricFlowPair.{u} I} {Q : MetricFlowPair.{u} J}
    (e : P.AEIsometry Q) (hP : K ⊆ I) (hQ : K ⊆ J) :
    (P.restrict hP).AEIsometry (Q.restrict hQ) where
  times := K ∩ e.times
  subset_left := fun _ ht => ⟨ht.1,e.subset_left ht.2⟩
  subset_right := fun _ ht => ⟨ht.1,e.subset_right ht.2⟩
  null_left := by
    apply measure_mono_null _ e.null_left
    exact fun _ hr => ⟨hr.1.2,fun ht => hr.2 ⟨hr.1.1,ht⟩⟩
  null_right := by
    apply measure_mono_null _ e.null_right
    exact fun _ hr => ⟨hr.1.2,fun ht => hr.2 ⟨hr.1.1,ht⟩⟩
  iso := e.iso.restrict inter_subset_right
  map_probability t := e.map_probability ⟨t,t.2.2⟩

/-- Measured composition law for rescalings. The probabilities are those of the
given conjugate heat flow, including their time labels. -/
def parabolicRescaleCompPairIsometry (P : MetricFlowPair.{u} I) (a b : ℝ≥0)
    [NeZero a] [NeZero b] (s t : ℝ) :
    ((P.parabolicRescale a s).parabolicRescale b t).AEIsometry
      (P.parabolicRescale (b*a) ((b:ℝ)^2*s+t)) := by
  let E := P.flow.parabolicRescaleCompIso a b s t
  have htimes := parabolicTimes_parabolicTimes P.times a b s t
  refine { times := parabolicTimes (parabolicTimes P.times a s) b t
           subset_left := Subset.rfl
           subset_right := htimes.subset
           null_left := ?_
           null_right := ?_
           iso := E
           map_probability := ?_ }
  · exact measure_mono_null (t := ∅) (fun _ h => h.2 h.1) (measure_empty)
  · apply measure_mono_null (t := ∅) _ (measure_empty)
    exact fun _ h => h.2 (htimes.symm.subset h.1)
  intro r
  let r' : parabolicTimes P.times (b*a) ((b:ℝ)^2*s+t) := ⟨r,htimes.subset r.2⟩
  let u := parabolicPreTime (parabolicPreTime r)
  let v := parabolicPreTime r'
  have huv : u = v := by
    apply Subtype.ext
    rw [show (u:ℝ) = _ from coe_parabolicPreTime_parabolicPreTime r,
      show (v:ℝ) = _ from coe_parabolicPreTime r',NNReal.coe_mul]
  let A := P.flow.parabolicRescaleEquiv a s (parabolicPreTime r)
  let B := (P.flow.parabolicRescale a s).parabolicRescaleEquiv b t r
  let C := P.flow.parabolicRescaleEquiv (b*a) ((b:ℝ)^2*s+t) r'
  change (((P.conjugate.probability u).toMeasure.map A).map B).map (E.slice r) =
    (P.conjugate.probability v).toMeasure.map C
  rw [Measure.map_map B.measurable A.measurable,
    Measure.map_map (E.slice r).continuous.measurable (B.measurable.comp A.measurable)]
  have he : (E.slice r) ∘ B ∘ A = C ∘ P.flow.sliceCongr huv := rfl
  rw [he]
  exact (Measure.map_map (μ := (P.conjugate.probability u).toMeasure) C.measurable
    (P.flow.sliceCongr huv).continuous.measurable).symm.trans
    (congrArg (Measure.map C) (P.conjugate.map_sliceCongr_probability P.flow huv))

end Bamler.MetricFlowPair
