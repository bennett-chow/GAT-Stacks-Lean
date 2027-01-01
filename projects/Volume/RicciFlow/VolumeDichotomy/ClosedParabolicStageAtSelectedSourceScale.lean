/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartBoundsAtSelectedScale
import RicciFlow.VolumeDichotomy.ClosedParabolicNeighborhoodOnOriginalTail
import RicciFlow.Bamler.MetricFlow.ParabolicStageExists

/-! # An actual parabolic stage at prescribed radii on the selected comparison rows -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


/-- The stage uses the prescribed original comparison representatives and its own
increasing subsequence. Its radii and relative time window depend only on the outer
scale. The volume bound needed for stage existence may depend on the center. -/
theorem parabolic_stage_at_prescribed_scale_on_selected_original_rows
    (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {b l ρ : ℝ} (hl : 0 < l) (hp : 0 < ρ) (small : (Module.finrank ℝ E : ℝ) * ρ < l)
    (testAge : (ρ / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (cap : b + ρ ^ 2 < 0)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (X : ∀ o : Option ℕ, (P.originalOpenPairs (o.map σ)).flow.SpaceTime)
    (conv : (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅) (tb : ((X none).time : ℝ) ≤ b)
    (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ P.rowCurvatureRadius (σ i)
      (P.originalOpenPoint (some (σ i)) (X (some i)))) :
    let A := P.original_strict_past_setting full conc
    let I (o : Option ℕ) := A.ordConnected_times (o.map σ)
    let N' (o : Option ℕ) := P.originalOpenPairs_nontrivial full (o.map σ)
    let C (o : Option ℕ) := A.regularPartsCompatible' (o.map σ)
    let D := ρ / 2
    Nonempty (ParabolicStage (P := fun o => P.originalOpenPairs (o.map σ)) I N' C
      (fun i => X (some i)) D (D ^ 2) (D ^ 2) (-(D ^ 2) / 2) (D ^ 2 / 2) (3 * ρ / 8)) := by
  intro A I N' C D
  obtain ⟨α, ap, charts⟩ := P.selected_positive_radius_chart_bounds_at_prescribed_scale
    full conc pole hl hp small testAge cap σ hσ X conv tb
  let z := X none
  let xs i := X (some i)
  have convergence := conv.congr_eventually (x := X)
    (y := extend (P := fun o => P.originalOpenPairs (o.map σ)) z xs) rfl (.of_forall fun _ => rfl)
  have outer : 0 < D := half_pos hp
  have d2 := sq_pos_of_pos outer
  have stageTop : (z.time : ℝ) + D ^ 2 / 2 < 0 :=
    (add_le_add tb (by dsimp only [D]; nlinarith [sq_nonneg ρ])).trans_lt cap
  apply exists_parabolicStage (A.comp_strictMono hσ) I N' C z xs convergence outer ap
    (Cc := (D ^ 2)⁻¹)
  · filter_upwards [charts, radius] with i chart high
    obtain ⟨φ,y,ht,hit,bounds,band⟩ := chart high
    obtain ⟨reg,⟨_,safe⟩,⟨_,curv⟩,vol⟩ :=
      regularClauses_of_bounds I N' C (o := some i) φ y ht hp bounds band
    dsimp only [xs]
    rw [← hit]
    exact ⟨reg, safe.isOpenUnscathed, curv.mono (fun _ hz => hz.1), vol⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · refine ⟨(z.time : ℝ) + -(D ^ 2) / 2 - 1, ?_, by linarith⟩
    change _ < (0 : ℝ)
    linarith [z.time.2.1]
  · obtain ⟨t, left, right⟩ := exists_between stageTop
    exact ⟨t, right, left⟩
  · positivity
  · dsimp only [D]
    linarith

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
