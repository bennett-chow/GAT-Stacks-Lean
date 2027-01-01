/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarGlobalSourceKernelBound
import RicciFlow.VolumeDichotomy.ClosedArbitraryLimitPoleRegularDensityBound

/-! # All original later poles of a selfsimilar closed limit share one heat coefficient -/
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
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Every ordinary pole, every age, and every prescribed earlier chart satisfy the
same four-dimensional upper bound. Source-row localization is allowed to depend
on the pole and the age. The limiting coefficient is fixed first. -/
theorem original_all_poles_chart_kernel_le_inverse_square_age
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (terminal : Q.HasSingletonSlice 0)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : (P.originalOpenPairs none).flow.SpaceTime) (ρ : ℝ≥0), 0 < ρ →
      ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      ∀ ht : (z.time : ℝ) - (ρ : ℝ)^2 ∈ interior K.lim.times, ∀ y : K.lim.Carrier,
        (P.originalOpenPairs none).flow.regularPartHeatKernel z
          (K.lim.toSpaceTime (y,⟨_,interior_subset ht⟩)) ≤ C / (ρ : ℝ)^4 := by
  obtain ⟨C,pos,rows⟩ := P.original_one_coefficient_kernel_bound_on_all_terminal_balls
    dim vanish good
  refine ⟨C,pos,?_⟩
  intro z ρ positive
  have posρ : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr positive
  obtain ⟨X,base,hX,exactTime⟩ := P.exists_row_point_at_same_time conc (P.originalOpenPoint none z)
  have hpast : ((X none).time : ℝ) < 0 := by rw [base]; exact z.time.2.1
  obtain ⟨u,initial,sameRows,hu⟩ :=
    P.exists_original_strict_past_admitted_points_identity X hX hpast
  have same : u none = z := by
    apply (Q.flow.restrictSpaceTimeEquiv inter_subset_right).injective
    exact Subtype.ext (initial.trans base)
  obtain ⟨R₀,one,localized⟩ :=
    P.exists_original_buffered_terminal_ball full conc terminal X hX hpast
  let R := max R₀ (2 * ρ)
  have cap := rows R (one.trans (le_max_left R₀ (2*ρ)))
  intro σ mono K ht y
  let xs (i : ℕ) := u (some (σ i))
  have family : extend (P := fun o => P.originalOpenPairs (o.map σ)) z xs =
      fun (o : Option ℕ) => u (o.map σ) := by
    funext o
    cases o with
    | none => exact same.symm
    | some i => rfl
  have converge := P.original_strict_past_actual_kernel_smooth_before_moving_pole full conc σ mono
    K z xs ∅ (by rw [family]; exact hu.comp_strictMono mono)
  let t := (z.time : ℝ)-(ρ : ℝ)^2
  have past : t < z.time := sub_lt_self _ (sq_pos_of_pos posρ)
  have limit := converge.1.tendsto_at (a := (t,y)) ⟨ht,past⟩
  have value : pullFun K.lim id ((P.originalOpenPairs none).flow.regularPartHeatKernel z)
      (t,y) = (P.originalOpenPairs none).flow.regularPartHeatKernel z
        (K.lim.toSpaceTime (y,⟨t,interior_subset ht⟩)) := dite_eq_left (interior_subset ht)
  apply value.ge.trans
  apply le_of_tendsto limit
  filter_upwards [K.eventually_embedding,mono.tendsto_atTop.eventually
    (localized.and (cap.and (sameRows.and exactTime)))] with i ek hrow
  obtain ⟨⟨_,hb₀,inBall⟩,⟨hb,bound⟩,equal,sync⟩ := hrow
  have large := starBall_mono (le_max_left R₀ (2*ρ)) hb
    (mem_iUnion.mpr ⟨hb₀,inBall⟩ : X (some (σ i)) ∈
      (P.poleRows (some (σ i))).flow.starBall (P.terminalRow (σ i)) R₀)
  rw [starBall_eq_parabolicBall hb] at large
  have hr : 2*(ρ : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_max_right R₀ (2*ρ))
  have rowTime : ((xs i).time : ℝ) = z.time := by
    exact (congrArg (fun a => (a.time : ℝ)) equal).trans sync
  have inR : P.originalOpenPoint (some (σ i)) (xs i) ∈
      (P.poleRows (some (σ i))).flow.parabolicBall (P.terminalRow (σ i)) R hb :=
    equal.symm ▸ large
  let point := ((K.chart i).slice ⟨t,ek.1 (interior_subset ht)⟩ (K.toCarrier i y)).val
  have upper := bound _ inR ρ ⟨posρ,by linarith only [hr]⟩ point
  change heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
    (P.ricciFlow (σ i)).locallySmooth (xs i).point.val (xs i).time point
      (((xs i).time : ℝ)-(ρ : ℝ)^2) ≤ C / (ρ : ℝ)^4 at upper
  rw [SmoothConvergence.pullFun,dite_eq_left (ek.1 (interior_subset ht))]
  have ageTime : ((xs i).time : ℝ)-(ρ : ℝ)^2 = t := congrArg (fun a : ℝ => a-(ρ : ℝ)^2) rowTime
  rwa [ageTime] at upper

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
