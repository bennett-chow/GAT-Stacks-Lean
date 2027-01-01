/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence

/-! # Closing a pointed past at an actual interior pole

On a subinterval ending at the pole time, the support of its heat kernel is the entire
slice before that time and a singleton at the pole. This gives a representative with a
terminal time for the same pointed past in the intrinsic measured flow distance. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
universe u
namespace Bamler.MetricFlowPair
variable {I W : Set ℝ} (P : MetricFlowPair.{u} I) (s : P.times) (x : P.flow.Slice s)
  (hW : W ⊆ P.times) (hT : IsGreatest W (s : ℝ))

/-- A past on an actual time window, including its terminal heat kernel. -/
abbrev closedPointedPastMeasure :=
  (P.flow.restrict hW).conjugateHeatKernelOfGreatest hT x

/-- The support pair retains the terminal singleton. -/
abbrev closedPointedPast := ofConjugateHeatFlowSupport (P.closedPointedPastMeasure s x hW hT)

theorem closedPointedPast_hasSingletonSlice : (P.closedPointedPast s x hW hT).HasSingletonSlice s :=
  hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    (F := P.flow.restrict hW) hT x

theorem closedPointedPastMeasure_support (t : W) (ht : (t : ℝ) < s) :
    ((P.closedPointedPastMeasure s x hW hT).probability t).toMeasure.support = univ := by
  rw [(P.flow.restrict hW).conjugateHeatKernelOfGreatest_probability hT x t]
  exact (P.flow.sliceSupport_eq_kernel_support ⟨t,hW t.2⟩ s ht x).symm.trans
    (P.sliceSupport_eq_univ _)

/-- The original slice and transition kernels are recovered jointly on every
strict-past subdomain by the inclusions of the actual heat kernel supports. -/
def closedPointedPastFlowIsometry {U : Set ℝ} (hU : U ⊆ W) (hbefore : U ⊆ Iio (s : ℝ)) :
    MetricFlow.FlowIsometry ((P.closedPointedPast s x hW hT).flow.restrict hU)
      (P.flow.restrict (hU.trans hW)) :=
  ofConjugateHeatFlowSupportFlowIsometry (P.closedPointedPastMeasure s x hW hT) hU
    (fun t => P.closedPointedPastMeasure_support s x hW hT ⟨t,hU t.2⟩ (hbefore t.2))

include hW hT in
private theorem closedWindow_subset : W ⊆ I ∩ Iic (s : ℝ) :=
  fun _ ht => ⟨P.subset (hW ht),hT.2 ht⟩

/-- Adding the terminal singleton to a strict pointed past preserves its measured
pair. The isometry retains every strict-past time in the given window. -/
def closedPointedPastIsometry :
    ((P.pointedPast s x).restrict (closedWindow_subset P s hW hT)).AEIsometry
      (P.closedPointedPast s x hW hT) := by
  let U := W ∩ Iio (s : ℝ)
  let V := ((P.pointedPast s x).restrict (closedWindow_subset P s hW hT))
  let hV : U ⊆ V.times := fun _ h => ⟨h.1,hW h.1,h.2⟩
  let hU : U ⊆ W := inter_subset_left
  let j := P.closedPointedPastFlowIsometry s x hW hT hU inter_subset_right
  let k : MetricFlow.FlowIsometry (V.flow.restrict hV) (P.flow.restrict (hU.trans hW)) := {
    slice t := {
      toFun := Subtype.val
      invFun y := ⟨y,by rw [P.sliceSupport_eq_univ]; exact mem_univ y⟩
      left_inv _ := rfl
      right_inv _ := rfl
      isometry_toFun := P.flow.supportFlow_isometry _ }
    map_kernel t r h y := P.flow.map_supportKernel _ _ h y }
  refine {
    times := U
    subset_left := hV
    subset_right := hU
    null_left := ?_
    null_right := ?_
    iso := k.trans j.symm
    map_probability := ?_ }
  · have hsub : V.times ⊆ U := fun _ ht => ⟨ht.1,ht.2.2⟩
    rw [sdiff_eq_empty.mpr hsub,measure_empty]
  · exact measure_mono_null (fun t (ht : t ∈ W \ U) =>
      show t ∈ {(s : ℝ)} from le_antisymm (hT.2 ht.1) (not_lt.mp fun h => ht.2 ⟨ht.1,h⟩))
      (measure_singleton _)
  · intro t
    apply (j.slice t).toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_injective
    let v := (V.conjugate.probability ⟨t,hV t.2⟩).toMeasure
    let w := ((P.closedPointedPast s x hW hT).conjugate.probability ⟨t,hU t.2⟩).toMeasure
    change (v.map ((k.trans j.symm).slice t)).map (j.slice t) = w.map (j.slice t)
    apply (Measure.map_map (μ := v) (j.slice t).continuous.measurable
      ((k.trans j.symm).slice t).continuous.measurable).trans
    have he : (j.slice t) ∘ ((k.trans j.symm).slice t) = (k.slice t) :=
      funext fun y => (j.slice t).apply_symm_apply _
    apply (congrArg (fun f => v.map f) he).trans
    exact (P.map_pointedPast_probability s x ⟨t,hW t.2.1,t.2.2⟩).trans
      ((ofConjugateHeatFlowSupport_map_probability (P.closedPointedPastMeasure s x hW hT)
        ⟨t,t.2.1⟩).trans ((P.flow.restrict hW).conjugateHeatKernelOfGreatest_probability
          hT x ⟨t,t.2.1⟩)).symm

/-- Restricting two measured pasts to a smaller measurable window with the same terminal
times can only decrease their intrinsic distance. This includes half-open source windows. -/
theorem fDistance_closedPointedPast_le_of_subset {J U : Set ℝ} (Q : MetricFlowPair.{u} J)
    (t : Q.times) (y : Q.flow.Slice t) (hV : W ⊆ Q.times) (hS : IsGreatest W (t : ℝ))
    (hU : U ⊆ W) (hm : MeasurableSet U) (hUs : IsGreatest U (s : ℝ))
    (hUt : IsGreatest U (t : ℝ)) :
    fDistance (P.closedPointedPast s x (hU.trans hW) hUs)
      (Q.closedPointedPast t y (hU.trans hV) hUt) ∅ ≤
        fDistance (P.closedPointedPast s x hW hT) (Q.closedPointedPast t y hV hS) ∅ := by
  have he {A B : Set ℝ} (L : MetricFlowPair.{u} A) (p : L.times) (z : L.flow.Slice p)
      (hBL : B ⊆ L.times) (hB : IsGreatest B (p : ℝ)) :=
    L.closedPointedPastIsometry p z hBL hB
  rw [← (he P s x (hU.trans hW) hUs).fDistance_eq_left (empty_subset _) _,
    ← (he Q t y (hU.trans hV) hUt).fDistance_eq_right (empty_subset _) _,
    ← (he P s x hW hT).fDistance_eq_left (empty_subset _) _,
    ← (he Q t y hV hS).fDistance_eq_right (empty_subset _) _]
  simpa only [empty_inter] using fDistance_restrict_le_of_subset
    (P.pointedPast s x) (Q.pointedPast t y) (closedWindow_subset P s hW hT)
    (closedWindow_subset Q t hV hS) hU hm ∅

end Bamler.MetricFlowPair
