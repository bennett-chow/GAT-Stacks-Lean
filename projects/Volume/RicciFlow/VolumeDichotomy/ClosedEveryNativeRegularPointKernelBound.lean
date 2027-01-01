/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedArbitraryLimitPoleRegularDensityBound
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCap

/-! # Local boundedness of the actual conjugate density on every regular chart -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.SmoothFlow MeasureTheory
attribute [local instance] borelOf
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The actual earlier heat density of an arbitrary strict-past pole is bounded in
absolute value at all regular points whose ages lie in a fixed positive finite band.
The bound precedes the choice of any earlier native chart. -/
theorem original_arbitrary_pole_native_regular_density_bound
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (terminal : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (z : (P.originalOpenPairs none).flow.SpaceTime)
    {α : ℝ} (positive : 0 < α) (β : ℝ≥0) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ ∈ Icc α (β : ℝ),
      ∀ w : (P.originalOpenPairs none).flow.regularPart,
      (w.val.time : ℝ) = z.time-ρ^2 →
      ‖(P.originalOpenPairs none).flow.regularPartHeatKernel z w.val‖ ≤ B := by
  let S := P.originalOpenPairs none
  have time : S.times = Iio h := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := time.symm ▸ ordConnected_Iio
  have past (t : ℝ) (ht : t ∈ S.times) : ∃ r ∈ S.times, r < t :=
    ⟨t-1,time.ge ((sub_one_lt t).trans (time.le ht)),sub_one_lt t⟩
  obtain ⟨B,pos,bound⟩ := P.original_arbitrary_pole_regular_density_upper dim full
    (dim.symm ▸ conc) terminal z positive β
  obtain ⟨σ,mono,ι,_,K,_,_,_,_,_,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass dim full terminal conc h17 hthree
  refine ⟨B,pos,?_⟩
  intro ρ age w ht
  have before : (w.val.time : ℝ) < z.time := ht.trans_lt (sub_lt_self _
    (sq_pos_of_pos (positive.trans_le age.1)))
  rw [Real.norm_eq_abs,abs_of_nonneg (regularPartHeatKernel_nonneg ord past w.property before)]
  obtain ⟨φ,neigh,⟨p,s⟩,eq⟩ := w.property
  have times : (s : ℝ) = z.time-ρ^2 :=
    (congrArg (fun y : S.flow.SpaceTime => (y.time : ℝ)) eq).trans ht
  have earlier : (s : ℝ) < z.time := times.trans_lt (sub_lt_self _
    (sq_pos_of_pos (positive.trans_le age.1)))
  let τ : Iio h := ⟨s,time.le (φ.times_subset s.2)⟩
  let T := {j : ι // (s : ℝ) ∈ interior (K j).lim.times}
  let a : S.times := ⟨s,φ.times_subset s.2⟩
  let U : Set (S.flow.Slice a) := ⋃ j : T,
    range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)
  let μ := S.flow.kernel a z.time earlier.le z.point
  let : IsProbabilityMeasure μ := (S.flow.kernelProbability a z.time earlier.le z.point).property
  have allMass : μ U = 1 := (mass τ).2 ⟨z.time,z.time.2.2⟩ earlier z.point
  have acc := isLeftAccumulationTime_of_leftOpen ord past a.2
  have op : IsOpen U := isOpen_iUnion fun j =>
    ((K j.val).lim.isOpenEmbedding_slice (interior_subset j.property) acc).isOpen_range
  have live : ∀ᵐ y ∂μ, y ∈ U := (mem_ae_iff_prob_eq_one op.measurableSet).mpr allMass
  have cap : ∀ᵐ y ∂μ, S.flow.regularPartHeatKernel z ⟨a,y⟩ ≤ B := by
    filter_upwards [live] with y hy
    obtain ⟨j,x,rfl⟩ := mem_iUnion.mp hy
    have actual := bound σ mono (K j.val) ρ age (times ▸ j.property) x
    let φj := (K j.val).lim
    have timeEq : (⟨(z.time : ℝ)-ρ^2,interior_subset (times ▸ j.property)⟩ : φj.times) =
        ⟨(s : ℝ),interior_subset j.property⟩ := Subtype.ext times.symm
    rw [timeEq] at actual
    exact actual
  have timeAt : (s : ℝ) = w.val.time :=
    congrArg (fun y : S.flow.SpaceTime => (y.time : ℝ)) eq
  have nearS : φ.times ∈ 𝓝[S.times] (s : ℝ) := timeAt.symm ▸ neigh
  rw [← eq]
  exact Closing.regular_kernel_cap_of_transition_ae_cap ord past φ z
    ⟨s.2,nearS⟩ earlier pos.le cap p

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
