/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleKernel
import RicciFlow.VolumeDichotomy.ClosedOriginalJointPoleRepresentatives
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectorySourceKernelCap
import RicciFlow.VolumeDichotomy.ClosedOriginalWaitingBall
import RicciFlow.Bamler.MetricFlow.StarDimension

/-! # A common density bound at a possibly singular pole of the prescribed limit -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- For an arbitrary strict-past pole and a fixed band of positive backward ages, the
physical closed-row bound passes to every earlier comparison chart. One constant
works even if the subsequence, chart, time and earlier point are chosen afterwards. -/
theorem original_arbitrary_pole_regular_density_upper (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (terminal : Q.HasSingletonSlice h) (z : (P.originalOpenPairs none).flow.SpaceTime)
    {α : ℝ} (positive : 0 < α) (β : ℝ≥0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      ∀ ρ ∈ Icc α (β : ℝ), ∀ ht : (z.time : ℝ)-ρ^2 ∈ interior K.lim.times,
      ∀ y : K.lim.Carrier, (P.originalOpenPairs none).flow.regularPartHeatKernel z
        (K.lim.toSpaceTime (y,⟨_,interior_subset ht⟩)) ≤ B := by
  obtain ⟨X,base,hX,exactTime⟩ := P.exists_row_point_at_same_time conc (P.originalOpenPoint none z)
  have hpast : ((X none).time : ℝ) < h := by rw [base]; exact z.time.2.1
  obtain ⟨u,initial,sameRows,hu⟩ :=
    P.exists_original_strict_past_admitted_points_identity X hX hpast
  have same : u none = z := by
    apply (Q.flow.restrictSpaceTimeEquiv inter_subset_right).injective
    exact Subtype.ext (initial.trans base)
  obtain ⟨R₀,one,localized⟩ :=
    P.exists_original_buffered_terminal_ball full conc terminal X hX hpast
  let R := max R₀ (2 * β)
  obtain ⟨B,pos,cap⟩ := P.eventually_original_terminal_ball_kernel_cap dim
    (one.trans (le_max_left R₀ (2*β))) positive
  refine ⟨B,pos,?_⟩
  intro σ mono K ρ age ht y
  let xs (i : ℕ) := u (some (σ i))
  have family : extend (P := fun o => P.originalOpenPairs (o.map σ)) z xs =
      fun (o : Option ℕ) => u (o.map σ) := by
    funext o
    cases o with
    | none => exact same.symm
    | some i => rfl
  have converge := P.original_strict_past_actual_kernel_smooth_before_moving_pole full conc σ mono
    K z xs ∅ (by rw [family]; exact hu.comp_strictMono mono)
  let t := (z.time : ℝ)-ρ^2
  have past : t < z.time := sub_lt_self _ (sq_pos_of_pos (positive.trans_le age.1))
  have limit := converge.1.tendsto_at (a := (t,y)) ⟨ht,past⟩
  have value : pullFun K.lim id ((P.originalOpenPairs none).flow.regularPartHeatKernel z)
      (t,y) = (P.originalOpenPairs none).flow.regularPartHeatKernel z
        (K.lim.toSpaceTime (y,⟨t,interior_subset ht⟩)) := dite_eq_left (interior_subset ht)
  apply value.ge.trans
  apply le_of_tendsto limit
  filter_upwards [K.eventually_embedding,mono.tendsto_atTop.eventually
    (localized.and (cap.and (sameRows.and exactTime)))] with i ek hrow
  obtain ⟨⟨_,hb₀,inBall⟩,⟨hb,bound⟩,equal,sync⟩ := hrow
  have large := starBall_mono (le_max_left R₀ (2*β)) hb
    (mem_iUnion.mpr ⟨hb₀,inBall⟩ : X (some (σ i)) ∈
      (P.poleRows (some (σ i))).flow.starBall (P.terminalRow (σ i)) R₀)
  rw [starBall_eq_parabolicBall hb] at large
  have hr : 2*(β : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_max_right R₀ (2*β))
  have rowTime : ((xs i).time : ℝ) = z.time := by
    exact (congrArg (fun a => (a.time : ℝ)) equal).trans sync
  have inR : P.originalOpenPoint (some (σ i)) (xs i) ∈
      (P.poleRows (some (σ i))).flow.parabolicBall (P.terminalRow (σ i)) R hb :=
    equal.symm ▸ large
  let point := ((K.chart i).slice ⟨t,ek.1 (interior_subset ht)⟩ (K.toCarrier i y)).val
  have upper := bound _ inR ρ ⟨age.1,by linarith [age.2]⟩ point
  change heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
    (P.ricciFlow (σ i)).locallySmooth (xs i).point.val (xs i).time point
      (((xs i).time : ℝ)-ρ^2) ≤ B at upper
  rw [SmoothConvergence.pullFun,dite_eq_left (ek.1 (interior_subset ht))]
  have ageTime : ((xs i).time : ℝ)-ρ^2 = t := congrArg (fun a : ℝ => a-ρ^2) rowTime
  rwa [ageTime] at upper

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
