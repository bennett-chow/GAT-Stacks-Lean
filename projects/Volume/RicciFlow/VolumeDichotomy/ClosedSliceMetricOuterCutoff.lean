/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceAtlasCutoff
import RicciFlow.VolumeDichotomy.ClosedSliceBallInTerminalWindow
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison

/-! # Smooth outer cutoffs localized in a terminal-pole comparison window -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- On an arbitrary open piece of the observed slice there are smooth
outer cutoff profiles at every positive metric radius. The support of one
minus the profile lies in a window defined using the designated terminal
pole. The window offset is independent of the metric radius. -/
theorem ClosedNoncollapsedLimitPresentation.original_outer_cutoffs_in_terminal_windows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h)
    (w : (closedLimitStrictPast Q full).Slice s) (n : ℕ)
    (V : Opens (SliceManifold (P.originalOpenPairs none).flow s n)) [SigmaCompactSpace V] :
    let F := (P.originalOpenPairs none).flow
    let τ : (P.originalOpenPairs none).times := ⟨s, s.2, full.ge (mem_Iic.mpr s.2.le)⟩
    let g := (SliceManifold.metric F s n).restrictOpen V
    let e (z : V) := SliceManifold.toSlice (F := F) (n := n) τ.2 z.val
    ∃ A : ℝ≥0, ∀ R : ℝ≥0, 0 < R → ∃ b : V → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ b ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, edist w (e z) ≤ R → b z = 0) ∧
      (∀ z, (2 * R : ℝ≥0) ≤ edist w (e z) → b z = 1) ∧
      (∀ z ∈ Function.support (fun q => 1 - b q),
        (⟨s, e z⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
        closedPastPoleCoverWindow Q full p s (A + 2 * R)) ∧
      ∀ z, Real.sqrt (normGradSqFun g b z) ≤
        (12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound) / R := by
  intro F τ g e
  obtain ⟨A, balls⟩ := closedPastPoleCoverWindow_contains_slice_balls Q full hH p s w
  refine ⟨A, ?_⟩
  intro R hr
  let d (z : V) := edist w (e z)
  have patch (x : V) : ∃ U : Opens V, x ∈ U ∧ ∀ a b : U, d a ≤ d b +
      riemannianEDistOf (g.restrictOpen U) a b := by
    let U : Opens V := ⊤
    refine ⟨U, mem_univ x, ?_⟩
    intro a b
    apply (edist_triangle w (e b) (e a)).trans
    apply add_le_add_right
    change edist (e b) (e a) ≤ riemannianEDistOf (g.restrictOpen U) a b
    rw [edist_comm (e b) (e a)]
    exact ((SliceManifold.edist_toSlice_le_riemannianEDistOf (F := F) τ.2 a.val.val b.val.val).trans
      (riemannianEDistOf_le_restrictOpen (SliceManifold.metric F s n) V a.val b.val)).trans
        (riemannianEDistOf_le_restrictOpen g U a b)
  obtain ⟨b, sm, unit, low, high, grad⟩ :=
    closedRegularSlice_exists_smooth_cutoff_of_local_radius_bounds g d patch R hr
  have outside (z : V) (far : ((2 * R : ℝ≥0) : ℝ≥0∞) ≤ d z) : b z = 1 := by
    apply high
    rw [show 2 * (R : ℝ) = ((2 * R : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    exact far
  refine ⟨b, sm, unit, fun z hz => low z (by simpa only [ENNReal.ofReal_coe_nnreal] using hz),
    outside, ?_, grad⟩
  intro z nz
  apply balls (2 * R) (e z)
  apply le_of_not_ge
  intro far
  exact nz (by simp [outside z far])

end RicciFlow.VolumeDichotomy
