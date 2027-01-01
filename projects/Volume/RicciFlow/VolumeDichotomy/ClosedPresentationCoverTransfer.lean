/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows
import RicciFlow.VolumeDichotomy.ClosedPastRecenterStarCover
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodLocalizedCover
import RicciFlow.Bamler.MetricFlow.PairTerminalPointConvergence

/-! # Passing localized covers to the limit along the original correspondence

This applies Bamler III's covering lemma to a closed presentation. The source
centers need not converge and the full time interval includes the terminal pole.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Bamler.Structure
open DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  (full : Q.times = Iic h) (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)

/-- Source and limiting terminal poles in the given varying family. -/
def terminalPoles : ∀ o, (P.poleRows o).flow.SpaceTime
  | none => ⟨⟨h, full.ge (mem_Iic.mpr le_rfl)⟩, p⟩
  | some n => P.terminalRow n

theorem terminalPoles_converge (hpoint : Q.HasSingletonSlice h) :
    P.comparison.PointConvergesWithin (fun o => (P.terminalPoles full p o).time)
      (fun o => (P.terminalPoles full p o).point) ∅ := by
  let top : ∀ o, IsGreatest (P.poleRows o).times h := fun o => match o with
    | none => full.symm ▸ isGreatest_Iic
    | some n => P.rowGreatest n
  let z : ∀ o, (P.poleRows o).flow.Slice ⟨h, (top o).1⟩ := fun o => match o with
    | none => p
    | some n => (P.terminalRow n).point
  have hz := P.converges.pointConvergesWithin_of_singleton_terminal top (by
    rintro (_ | n)
    · exact hpoint.choose_spec
    · exact (P.row_concentrated_singleton n).2.choose_spec) z
  have he : P.terminalPoles full p = fun o => ⟨⟨h, (top o).1⟩, z o⟩ := by
    funext o
    cases o <;> rfl
  rw [he]
  exact hz

/-- Original closed rows cover a set in an enlarged terminal window by
balls of radius r/8. The enlargement of the window has zero forward time. -/
def RowWindowCover (s : Iio h) (A r : ℝ≥0) (k : ℕ)
    (B : ∀ n, Set (P.poleRows (some n)).flow.SpaceTime) : Prop :=
  let T : ℝ≥0 := ⟨h-s, sub_nonneg.mpr s.2.le⟩
  ∀ᶠ n in atTop, ∃ C : Finset (P.poleRows (some n)).flow.SpaceTime, C.card ≤ k ∧
    ∀ z ∈ B n, ∀ hb : h-((T+1 : ℝ≥0) : ℝ) ∈ (P.poleRows (some n)).times,
      z ∈ (P.poleRows (some n)).flow.parabolicNeighborhood (P.terminalRow n) (A+1) (T+1) 0 hb →
        ∃ c ∈ C, z ∈ (P.poleRows (some n)).flow.starBall c (r/8)

/-- The original cardinal bound survives at the limit. Only membership of
the representatives in B and coverings on the actual closed rows are assumed. -/
theorem exists_pole_window_cover_of_row_covers (hpoint : Q.HasSingletonSlice h)
    (s : Iio h) (A r : ℝ≥0) (hr : 0 < r) (k : ℕ)
    (D : Set (closedLimitStrictPast Q full).SpaceTime)
    (B : ∀ n, Set (P.poleRows (some n)).flow.SpaceTime)
    (ha : ∀ w ∈ D, ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime,
      y none = closedPastOriginalPoint Q full w ∧
        P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ B n)
    (hc : P.RowWindowCover s A r k B) :
    ∃ C : Finset Q.flow.SpaceTime,
      (closedPastOriginalPoint Q full '' (D ∩ closedPastPoleCoverWindow Q full p s A) ⊆
        ⋃ c ∈ C, Q.flow.starBall c r) ∧ C.card ≤ k := by
  let T : ℝ≥0 := ⟨h-s, sub_nonneg.mpr s.2.le⟩
  let S : ∀ o, Set (P.poleRows o).flow.SpaceTime := fun o => match o with
    | none => closedPastOriginalPoint Q full '' D
    | some n => B n
  have hb (m : ℝ≥0) : h-(m : ℝ) ∈ Q.times := full.ge (sub_le_self _ m.coe_nonneg)
  have hd : h-T-(r^2 : ℝ≥0) ∈ Q.times := full.ge
    ((sub_le_self _ (NNReal.coe_nonneg _)).trans (sub_le_self _ T.coe_nonneg))
  obtain ⟨C, _, hcard, hcov⟩ :=
    exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers
      P.converges (full.symm ▸ ordConnected_Iic) (fun _ => Subset.rfl)
      (P.terminalPoles full p) (P.terminalPoles_converge full p hpoint)
      (fun _ => rfl) P.rowGreatest (lt_add_one A) (lt_add_one T) hr
      (hb T) (hb (T+1)) hd S k (by
        rintro _ ⟨w, hw, rfl⟩
        exact ha w hw) (by
        filter_upwards [hc] with n hn
        obtain ⟨D', hD', hh'⟩ := hn
        refine ⟨D', hD', ?_⟩
        intro z hz hb' hm
        obtain ⟨c, hc', hball⟩ := hh' z hz hb' hm
        obtain ⟨hp, hp'⟩ := mem_iUnion.mp hball
        exact ⟨c, hc', hp, hp'⟩)
  refine ⟨C, ?_, hcard⟩
  rintro _ ⟨w, ⟨hw, hm⟩, rfl⟩
  obtain ⟨c, hC, hc', hh'⟩ := hcov (closedPastOriginalPoint Q full w)
    ⟨⟨w, hw, rfl⟩, (mem_closedPastPoleCoverWindow_iff Q full p s A w).mp hm⟩
  exact mem_iUnion₂.mpr ⟨c, hC, mem_iUnion.mpr ⟨hc', hh'⟩⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
