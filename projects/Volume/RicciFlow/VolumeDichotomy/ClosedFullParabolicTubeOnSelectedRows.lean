/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartBoundsAtSelectedScale
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeClockEverywhere
import RicciFlow.VolumeDichotomy.ClosedDistinguishedDensityOnUnscathedClockBall
import RicciFlow.VolumeDichotomy.ClosedParabolicNeighborhoodOnOriginalTail
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.VolumeDichotomy.ClosedOriginalExtractedSmoothLocusTransport
import RicciFlow.VolumeDichotomy.ClosedVaryingPoleRepresentative
import RicciFlow.VolumeDichotomy.ClosedOriginalIdentityAdmission
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence

/-! # The full prescribed-scale tube on any selected original comparison -/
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

set_option maxHeartbeats 1400000 in
-- The native smooth locus of the extracted rows agrees with the reindexed correspondence.
/-- A prescribed scale on selected original rows gives a full two-sided tube in
the smooth convergence locus of that very selection. The limiting clock, metric
and spacetime use the original pair. -/
theorem full_tube_at_prescribed_scale_on_selected_rows
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {b l ρ : ℝ} (hl : 0 < l) (hp : 0 < ρ) (small : (Module.finrank ℝ E : ℝ) * ρ < l)
    (testAge : (ρ / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (cap : b + ρ ^ 2 < 0)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (X : ∀ o : Option ℕ, (P.originalOpenPairs (o.map σ)).flow.SpaceTime)
    (conv : (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅) (tb : ((X none).time : ℝ) ≤ b)
    (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ P.rowCurvatureRadius (σ i)
      (P.originalOpenPoint (some (σ i)) (X (some i)))) :
    let A := P.original_strict_past_setting full (hdim.symm ▸ conc)
    let I := A.ordConnected_times
    let N := P.originalOpenPairs_nontrivial full
    let C := A.regularPartsCompatible'
    let S := regularSpacetime I N C none
    let r := ρ / 2
    let z := X none
    ∃ reg : z ∈ (P.originalOpenPairs none).flow.regularPart,
      let p := (⟨z,reg⟩ : (P.originalOpenPairs none).flow.regularPart)
      Subtype.val '' S.openParabolicNbhd p r (r ^ 2) (r ^ 2) ⊆
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ ∧
      S.IsOpenUnscathed p r (r ^ 2) (r ^ 2) ∧
      S.RmBoundedOn (S.openParabolicNbhd p r (r ^ 2) (r ^ 2)) (r ^ 2)⁻¹ := by
  intro A I N C S r z
  have cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
  let Iσ (o : Option ℕ) := I (o.map σ)
  let Nσ (o : Option ℕ) := N (o.map σ)
  let Cσ (o : Option ℕ) := C (o.map σ)
  let Aσ := A.comp_strictMono hσ
  have rp : 0 < r := half_pos hp
  have r2 : 0 < r^2 := sq_pos_of_pos rp
  have last : (z.time : ℝ)+r^2 < 0 :=
    (add_le_add tb (by dsimp only [r]; nlinarith [sq_nonneg ρ])).trans_lt cap
  obtain ⟨α,ap,charts⟩ := P.selected_positive_radius_chart_bounds_at_prescribed_scale
    full cc pole hl hp small testAge cap σ hσ X conv tb
  let xs i := X (some i)
  have convergence := conv.congr_eventually (x := X) (y := extend z xs) rfl
    (.of_forall fun _ => rfl)
  have before : (z.time : ℝ) < 0 := z.time.2.1
  obtain ⟨u,zu,uh⟩ := exists_between before
  have top : ∃ v ∈ P.originalOpenTimes none, (z.time : ℝ) < v := ⟨u,uh,zu⟩
  obtain ⟨reg,_,tp,upper,bound,safe,curv,witness,disappears⟩ :=
    exists_unscathedTime Aσ Iσ Nσ Cσ z xs convergence top r (r^2) (r^2) (r^2)⁻¹ α rp r2 r2 ap (by
      filter_upwards [charts,radius] with i chart high
      obtain ⟨φ,y,ht,hit,bounds,band⟩ := chart high
      obtain ⟨reg,⟨_,safe⟩,⟨_,curv⟩,vol⟩ :=
        regularClauses_of_bounds Iσ Nσ Cσ (o := some i) φ y ht hp bounds band
      dsimp only [xs]
      rw [← hit]
      exact ⟨reg,safe.isOpenUnscathed,curv.mono (fun _ hz => hz.1),vol⟩)
  let p := (⟨z,reg⟩ : (P.originalOpenPairs none).flow.regularPart)
  let T := S.unscathedTime p r (r^2) (r^2)
  have cover := openParabolicNbhd_subset_smoothSet Aσ Iσ Nσ Cσ xs p bound witness
  have eq : T = r^2 := by
    apply le_antisymm upper
    by_contra! short
    have neg : (z.time : ℝ) + T < 0 := (add_lt_add_right short _).trans last
    obtain ⟨q,tq,qp⟩ := exists_between neg
    have vanish := (disappears short ⟨q,qp,tq⟩).2 (r/2) (half_lt_self rp)
    have clock := P.native_clock_derivative_nonpositive_everywhere hdim full pole conc
      h17 hthree hε good W anchor
    exact (distinguished_density_cannot_disappear_on_unscathed_ball (P.originalOpenPairs none)
      (P.originalOpenPairs_times full none) (I none) (N none) (C none) (Module.finrank ℝ E)
      W clock p rp r2 tp (half_pos rp) neg safe) vanish
  refine ⟨reg,?_⟩
  have certified : Subtype.val '' S.openParabolicNbhd p r (r^2) T ⊆
      P.originalSelectedSmoothLocus full cc σ ∧ S.IsOpenUnscathed p r (r^2) T ∧
      S.RmBoundedOn (S.openParabolicNbhd p r (r^2) T) (r^2)⁻¹ := ⟨cover,safe,curv⟩
  exact eq ▸ certified

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
