/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientShrinkingSliceRealization
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashOriginalDimension
import RicciFlow.VolumeDichotomy.TangentMetricRegularity
import RicciFlow.VolumeDichotomy.ClosedLimitIntrinsic
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # The smooth shrinking-slice field of the selected closed tangent -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

include P in
/-- Strict-past slices of a future-continuous original closed limit are intrinsic.
Almost-everywhere intrinsicity passes from the closed rows and full slice support
upgrades it pointwise on the actual limit. -/
theorem original_negative_slice_intrinsic (full : Q.times = Iic 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (future : Q.flow.IsFutureContinuous) (s : Q.times) (past : (s : ℝ) < 0) :
    Q.flow.IsIntrinsicAt s := by
  let hI : Q.times.OrdConnected := full.symm ▸ ordConnected_Iic
  have hconc (o : Option ℕ) : (P.poleRows o).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    cases o with
    | none => exact hH
    | some n => exact (P.row_concentrated_singleton n).1
  have almost := P.converges.isAlmostAlwaysIntrinsic ordConnected_Iic hconc
    (fun n => (closedPoleHeatPair_intrinsic le_rfl (P.depth n) (P.metric n) (P.ricciFlow n)
      (P.pole n)).isAlmostAlwaysIntrinsic)
  let U : Set Q.times := {t | Q.flow.IsIntrinsicAt t}
  have dense : Dense U := by
    intro t
    have below : ∃ v ∈ Q.times, v < (t : ℝ) := ⟨t - 1,
      full.ge (mem_Iic.mpr ((sub_lt_self _ one_pos).le.trans (Q.subset t.2))),
      sub_lt_self _ one_pos⟩
    obtain ⟨a,_,intr,conv⟩ := almost.exists_seq_isIntrinsicAt_tendsto hI below
    exact mem_closure_of_tendsto (tendsto_subtype_rng.mpr conv) (Eventually.of_forall intr)
  let terminal : Q.times := ⟨0,full.ge (mem_Iic.mpr le_rfl)⟩
  exact Q.flow.isIntrinsicAt_of_isFutureContinuous hI hH Q.sliceSupport_eq_univ dense
    (fun _ ht => ht) future ⟨terminal,past,Q.nonempty_slice terminal⟩

/-- Every wholly spacetime-regular negative slice carries the complete shrinking soliton
from its own closed presentation and its distinguished kernel density. -/
theorem tangent_shrinking_slice_of_spacetime_regular
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (hpole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (future : Q.flow.IsFutureContinuous)
    (q : Q.times) (before : (q : ℝ) < 0)
    (reg : ∀ x : Q.flow.Slice q, Q.flow.IsRegularPoint ⟨q,x⟩) :
    Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (Q.flow.Slice q)) := by
  let R := P.originalOpenPairs none
  have allTimes : R.times = Iio 0 := P.originalOpenPairs_times full none
  have op : IsOpen R.times := allTimes.symm ▸ isOpen_Iio
  have left (t : R.times) : IsLeftAccumulationTime R.times t :=
    isLeftAccumulationTime_of_isOpen op t.2
  have S := P.original_strict_past_setting full (hdim.symm ▸ hH)
  let s : R.times := ⟨q,allTimes.ge before⟩
  have intrinsic := P.original_negative_slice_intrinsic full (hdim.symm ▸ hH) future q before
  apply P.ancient_shrinking_slice_of_selfsimilar_rows hdim full hpole hH h17 hthree
    vanish good s intrinsic
  intro x
  have regular : R.flow.IsRegularPoint ⟨s,x⟩ := (isRegularPoint_restrict_iff (F := Q.flow)
    (inter_subset_right : R.times ⊆ Q.times) (S.ordConnected_times none)
    (op.preimage continuous_subtype_val) left ⟨s,x⟩).mpr (reg x)
  obtain ⟨φ,nb,⟨⟨y,st⟩,hit⟩⟩ := regular
  have time : (st : ℝ) = s := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hit
  have d := Closing.original_native_regular_chart_dim_four P hdim full hpole hH h17 hthree
    φ y s ⟨time ▸ st.2,nb⟩
  exact ⟨φ,d,nb,⟨(y,st),hit⟩⟩

/-- Given the metric-to-spacetime regularity implication, the frozen shrinking-slice
field follows directly from the closed rows and future continuity at every negative time. -/
theorem tangent_shrinking_slices_of_selfsimilar_rows
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (hpole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (future : Q.flow.IsFutureContinuous)
    (reg : ∀ s : Q.times, (s : ℝ) < 0 → ∀ x : Q.flow.Slice s,
      IsMetricRegularPoint 4 x → Q.flow.IsRegularPoint ⟨s,x⟩) :
    ∀ s : Q.times, (s : ℝ) < 0 → (∀ x : Q.flow.Slice s, IsMetricRegularPoint 4 x) →
      Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (Q.flow.Slice s)) := by
  intro q before metricReg
  exact P.tangent_shrinking_slice_of_spacetime_regular hdim full hpole hH h17 hthree vanish
    good future q before (fun x => reg q before x (metricReg x))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
