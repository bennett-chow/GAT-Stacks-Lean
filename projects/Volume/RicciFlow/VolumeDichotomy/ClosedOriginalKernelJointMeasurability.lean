/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim

/-! # Joint Borel measurability of the actual two-point heat density -/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Joint continuity holds at every strict-past regular argument, including
zero-dimensional native charts and an arbitrary later pole. -/
theorem continuousAt_original_two_point_heat_kernel_of_regular
    {I : Set ℝ} (F : MetricFlow I) (ord : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (p y : F.SpaceTime) (regular : y ∈ F.regularPart) (earlier : (y.time : ℝ) < p.time) :
    ContinuousAt (fun q : F.SpaceTime × F.SpaceTime => F.regularPartHeatKernel q.1 q.2) (p,y) := by
  obtain ⟨φ,near,atPoint⟩ := regular
  have dim : F.HasLocalDimension y φ.dim := ⟨φ,rfl,near,atPoint⟩
  rcases Nat.eq_zero_or_pos φ.dim with h | h
  · exact continuousAt_regularPartHeatKernel_of_dim_eq_zero ord past (h ▸ dim) earlier
  · exact continuousAt_regularPartHeatKernel ord past h dim earlier

/-- Along a continuous choice of the two spacetime points the actual kernel is
measurable, including changes of regular dimension and coincidence of the pole times.
Its assigned value outside the strict-past regular locus is zero. -/
theorem measurable_original_two_point_heat_kernel
    {I : Set ℝ} (F : MetricFlow I) (ord : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (p y : Y → F.SpaceTime) (cp : Continuous p) (cy : Continuous y) :
    Measurable (fun z => F.regularPartHeatKernel (p z) (y z)) := by
  classical
  let U := {z | y z ∈ F.regularPart ∧ ((y z).time : ℝ) < (p z).time}
  let K (z : Y) := F.regularPartHeatKernel (p z) (y z)
  have op : IsOpen U := (F.isOpen_regularPart.preimage cy).inter
    (isOpen_lt (F.continuous_time.comp cy) (F.continuous_time.comp cp))
  have smoothPart : ContinuousOn K U := by
    intro z hz
    have pair := continuousAt_original_two_point_heat_kernel_of_regular F ord past
      (p z) (y z) hz.1 hz.2
    exact (pair.comp (f := fun q : Y => (p q, y q)) (x := z)
      (cp.prodMk cy).continuousAt).continuousWithinAt
  have outside : U.piecewise K 0 = K := by
    funext z
    by_cases hz : z ∈ U
    · exact piecewise_eq_of_mem _ _ _ hz
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      exact (regularPartHeatKernel_of_not_mem (F := F) hz).symm
  rw [show (fun z => F.regularPartHeatKernel (p z) (y z)) = U.piecewise K 0 from outside.symm]
  exact smoothPart.measurable_piecewise continuousOn_const op.measurableSet

end RicciFlow.VolumeDichotomy
