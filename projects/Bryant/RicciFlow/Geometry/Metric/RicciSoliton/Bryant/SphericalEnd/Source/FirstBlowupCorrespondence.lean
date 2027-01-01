/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupIsometry
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCorrespondence
import RicciFlow.Bamler.MetricFlow.CorrespondenceConullRestriction
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow

/-! # The recentered measured convergence in full, original closed Ricci-flow coordinates

The single terminal time may be discarded from the admitted comparison times. This allows
the earlier full source slices to be used without identifying a singleton with a manifold. -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
/-- A correspondence still converges after removing the upper face from its admitted
times, while keeping the closed upper face in the ambient time domain. -/
theorem ConvergesWithin.exists_omit_upper_time {a b : ℝ}
    {P : Option ℕ → MetricFlowPair.{u} (Ioc a b)}
    {C : Correspondence.{u, u} (fun o => (P o).flow) (Ioc a b)}
    (h : ConvergesWithin P C ∅) :
    ∃ D : Correspondence.{u, u} (fun o => (P o).flow) (Ioc a b),
      (∀ i, D.times i ⊆ Ioo a b) ∧ ConvergesWithin P D ∅ := by
  let U := Ioo a b
  let hU : U ⊆ Ioc a b := Ioo_subset_Ioc_self
  have hn : volume (Ioc a b \ U) = 0 := measure_mono_null (fun t ht =>
    show t ∈ {b} from le_antisymm ht.1.2 (not_lt.mp fun h => ht.2 ⟨ht.1.1,h⟩)) (measure_singleton b)
  let A := C.restrictTime hU
  let D := A.extendAmbient hU
  refine ⟨D,fun _ => inter_subset_right,?_⟩
  refine (convergesWithin_iff P D ∅).mpr ⟨h.1,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => bot_le)
    (fun n => (A.fDistanceWithin_extendAmbient_le hU hn).trans
      (C.fDistanceWithin_restrictConullTime_le hU (empty_subset _) hn))
end Bamler.MetricFlowPair

namespace BryantBlueprint.FirstBlowupSlab
open SmoothFlow
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
  {K : ℕ → KernelFunction S.Space}
  (hK : ∀ n, IsEvolvingHeatKernel S.solution.family.metric (B.initial n) (B.terminal n) (K n))
  (hKr : ∀ n, IsEvolvingHeatKernelOn (B.metric n) (Ioc a b) (B.normalizedKernel n (K n)))

abbrev measure (n : ℕ) : (B.flow hKr n).ConjugateHeatFlow :=
  (B.flow hKr n).conjugateHeatKernelOfGreatest B.greatest (B.physicalPole n)

variable {F : MetricFlow.{u} (Ioc a b)} (ν : F.ConjugateHeatFlow)
local notation "Q" => ofConjugateHeatFlowSupport ν

abbrev nativePairs (ρ : ℕ → ℕ) (o : Option ℕ) :
    MetricFlowPair.{u} (o.elim (Ioc a b) (fun _ => Ioc a b)) :=
  match o with
  | none => Q
  | some n => ofConjugateHeatFlowSupport (B.measure hKr (ρ n))

/-- The correspondence in the native original-source radius theorem has the full closed
manifolds as source slices, and the actual limit heat-kernel support as its target. -/
abbrev fullFlow (o : Option ℕ) : MetricFlow.{u} (B.nativePairs hKr ν id o).times :=
  match o with
  | none => (Q).flow
  | some n => B.flow hKr n

private def fullMeasure (o : Option ℕ) : (B.fullFlow hKr ν o).ConjugateHeatFlow :=
  match o with
  | none => (Q).conjugate
  | some n => B.measure hKr n

include hK in
/-- The selected measured limit in a common correspondence for the full closed metrics and their
true recentered smooth heat kernels. This is the exact distance input of the original atlas. -/
theorem exists_fullFlow_correspondence
    {C : Correspondence.{u, u} (fun o => (sequenceFamily B.pair Q o).flow) (Ioc a b)}
    (hc : ConvergesWithin (sequenceFamily B.pair Q) C ∅) :
    ∃ D : Correspondence.{u, u} (B.fullFlow hKr ν) (Ioc a b),
      ∀ c d, Icc c d ⊆ Ioc a b →
        Tendsto (fun n => (D.restrictTime (inter_subset_left : Ioc a b ∩ Icc c d ⊆ Ioc a b))
          |>.fDistanceWithin (some n) none (B.measure hKr n) (Q).conjugate ∅) atTop (𝓝 0) := by
  obtain ⟨D,hD,hconv⟩ := hc.exists_omit_upper_time
  let U := Ioo a b
  let hU : U ⊆ Ioc a b := Ioo_subset_Ioc_self
  let old n := B.originalPair n
  let j (n : ℕ) : FlowIsometry ((B.pair n).flow.restrict hU) ((B.flow hKr n).restrict hU) :=
    ((old n).closedPointedPastFlowIsometry ⟨b,B.actual n (right_mem_Icc.mpr B.lower_lt.le)⟩
      (B.pole n) (B.slabInclusion n) B.greatest hU Ioo_subset_Iio_self).trans
        ((B.flowIsometry hK hKr n).restrict hU)
  let T : D.SliceTransport (B.fullFlow hKr ν) := {
    e o := match o with
      | none => fun _ => IsometryEquiv.refl _
      | some n => fun r => (j n).slice ⟨r,hD _ r.2.1⟩
    kernel := by
      intro o
      cases o with
      | none => intro s t h x; exact Measure.map_id
      | some n =>
        intro s t h x
        exact (j n).map_kernel ⟨s,hD _ s.2.1⟩ ⟨t,hD _ t.2.1⟩ h x }
  refine ⟨T.correspondence,T.tendsto_fDistanceWithin_on_compacts (B.fullMeasure hKr ν)
    ?_ (hconv.convergesWithinOnCompacts (fun _ _ h => Eventually.of_forall fun _ => h))
    (D.subset_ambient _) (fun _ _ h => Eventually.of_forall fun _ => h)⟩
  intro o
  cases o with
  | none => intro t; exact Measure.map_id
  | some n =>
    intro r
    let v : Ioc a b := ⟨r,r.2.2⟩
    let s : (old n).times := ⟨b,B.actual n (right_mem_Icc.mpr B.lower_lt.le)⟩
    let μ := (old n).closedPointedPastMeasure s (B.pole n) (B.slabInclusion n) B.greatest
    let E := (B.flowIsometry hK hKr n).slice v
    let i := ofConjugateHeatFlowSupportSliceIsometry μ v
      ((old n).closedPointedPastMeasure_support s (B.pole n) (B.slabInclusion n) B.greatest
        v (hD _ r.2.1).2)
    change ((B.pair n).conjugate.probability v).toMeasure.map (E ∘ i) =
      ((B.flow hKr n).conjugateHeatKernelOfGreatest B.greatest (B.physicalPole n)).probability v
    apply (Measure.map_map E.continuous.measurable i.continuous.measurable).symm.trans
    apply (congrArg (Measure.map E) (ofConjugateHeatFlowSupport_map_probability μ v)).trans
    apply (congrArg (Measure.map E) ((old n).flow.restrict (B.slabInclusion n)
      |>.conjugateHeatKernelOfGreatest_probability B.greatest (B.pole n) v)).trans
    exact ((B.flowIsometry hK hKr n).map_kernel v ⟨b,B.greatest.1⟩ v.2.2 (B.pole n)).trans
      ((B.flow hKr n).conjugateHeatKernelOfGreatest_probability B.greatest
        (B.physicalPole n) v).symm

end BryantBlueprint.FirstBlowupSlab
