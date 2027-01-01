/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelConcentratingTests
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # The zero-extended ordinary heat density on the ambient physical slices -/
noncomputable section
open Set Filter Function Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual regular heat kernel, defined as zero off its native past-regular
domain, is lower semicontinuous in both spacetime variables. -/
theorem closedOrdinaryKernel_lowerSemicontinuous (hI : I.OrdConnected)
    (past : ∀ t ∈ I, ∃ s ∈ I, s < t) :
    LowerSemicontinuous (fun q : F.SpaceTime × F.SpaceTime => F.regularPartHeatKernel q.1 q.2) := by
  have nonneg (q : F.SpaceTime × F.SpaceTime) : 0 ≤ F.regularPartHeatKernel q.1 q.2 := by
    by_cases ok : q.2 ∈ F.regularPart ∧ (q.2.time : ℝ) < q.1.time
    · exact regularPartHeatKernel_nonneg hI past ok.1 ok.2
    · rw [regularPartHeatKernel_of_not_mem ok]
  intro q
  by_cases ok : q.2 ∈ F.regularPart ∧ (q.2.time : ℝ) < q.1.time
  · obtain ⟨d,dim⟩ := isRegularPoint_iff_exists_hasLocalDimension.mp ok.1
    by_cases zer : d = 0
    · exact (continuousAt_regularPartHeatKernel_of_dim_eq_zero hI past (zer ▸ dim)
        ok.2).lowerSemicontinuousAt
    · exact (continuousAt_regularPartHeatKernel hI past (Nat.pos_of_ne_zero zer) dim
        ok.2).lowerSemicontinuousAt
  · intro v hv
    change v < F.regularPartHeatKernel q.1 q.2 at hv
    rw [regularPartHeatKernel_of_not_mem ok] at hv
    exact .of_forall fun z => hv.trans_le (nonneg z)

/-- The ordinary kernel is Borel measurable on the whole fixed earlier slice,
including the singular set, for every specified later pole. -/
theorem closedSlice_measurable_ordinary_kernel (hI : I.OrdConnected)
    (past : ∀ t ∈ I, ∃ s ∈ I, s < t) (p : F.SpaceTime) (s : I) :
    Measurable (fun y : F.Slice s => F.regularPartHeatKernel p ⟨s,y⟩) := by
  have incl := F.continuous_sliceInclusion s (isLeftAccumulationTime_of_leftOpen hI past s.2)
  have cont : Continuous (fun y : F.Slice s => (p,(⟨s,y⟩ : F.SpaceTime))) :=
    continuous_const.prodMk incl
  apply LowerSemicontinuous.measurable
  intro y v hv
  exact (cont.tendsto y).eventually
    (closedOrdinaryKernel_lowerSemicontinuous (F := F) hI past (p,⟨s,y⟩) v hv)

end RicciFlow.VolumeDichotomy
