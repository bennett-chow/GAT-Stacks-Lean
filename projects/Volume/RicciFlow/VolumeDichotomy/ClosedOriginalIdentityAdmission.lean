/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAdmittedPointConvergence

/-! # Admission on the unchanged original row sequence

Only finitely many early poles are replaced. The existing admitted-family
convergence engine preserves the same actual comparison and retained set.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open scoped Topology Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- An interior convergent pole family admits actual strict-past representatives
on the same sequence, preserving its limit, late rows and retained time set. -/
theorem exists_original_strict_past_admitted_points_identity
    (X : ∀ o, (P.poleRows o).flow.SpaceTime) {J : Set ℝ}
    (hx : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) J)
    (ht : ((X none).time : ℝ) < h) :
    ∃ z : ∀ o, (P.originalOpenPairs o).flow.SpaceTime,
      P.originalOpenPoint none (z none) = X none ∧
      (∀ᶠ k in atTop, P.originalOpenPoint (some k) (z (some k)) = X (some k)) ∧
      P.originalOpenComparison.PointConvergesWithin
        (fun o => (z o).time) (fun o => (z o).point) J := by
  classical
  let Z₀ : (P.originalOpenPairs none).flow.SpaceTime :=
    ⟨⟨(X none).time, ht, (X none).time.2⟩, (X none).point⟩
  have fallback (k : ℕ) : (-1/2 : ℝ) ∈ (P.originalOpenPairs (some k)).times := by
    have hd := Nat.cast_nonneg (α := ℝ) (P.depth k)
    change (-1/2 : ℝ) ∈ Ioo (-((P.depth k : ℝ) + 1)) h ∩
      Icc (-((P.depth k : ℝ) + 1)) h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let z (o : Option ℕ) : (P.originalOpenPairs o).flow.SpaceTime := by
    cases o with
    | none => exact Z₀
    | some k =>
      exact if hu : ((X (some k)).time : ℝ) ∈ P.originalOpenTimes (some k) then
        ⟨⟨(X (some k)).time, hu, (X (some k)).time.2⟩, (X (some k)).point⟩
      else ⟨⟨_, fallback k⟩, Classical.choice
        ((P.originalOpenPairs (some k)).nonempty_slice ⟨_, fallback k⟩)⟩
  have hd : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  let a : ℝ := (X none).time - 1
  have hT := hx.1.eventually (isOpen_Ioo.mem_nhds (show ((X none).time : ℝ) ∈ Ioo a h from
    ⟨by dsimp only [a]; linarith, ht⟩))
  have hlate : ∀ᶠ k in atTop, P.originalOpenPoint (some k) (z (some k)) = X (some k) := by
    filter_upwards [hT, hd.eventually (eventually_gt_atTop (-a))] with k hk hdep
    have hu : ((X (some k)).time : ℝ) ∈ P.originalOpenTimes (some k) :=
      ⟨by change -((P.depth k : ℝ) + 1) < _; linarith [hk.1], hk.2⟩
    simp only [z, dite_eq_left hu]
    rfl
  let w o := P.originalOpenPoint o (z o)
  have h₀ : w none = X none := rfl
  have hconv := hx.congr_eventually (x := X) (y := w) h₀.symm (hlate.mono fun _ e => e.symm)
  refine ⟨z, h₀, hlate, originalVaryingRows_pointConvergesWithin_of_admitted
    (fun o => P.poleRows o) P.comparison
    (fun o => P.originalOpenTimes_subset o) (hA := Iio_subset_Iic_self)
    (fun o => (z o).time) (fun o => (z o).point) ?_ hconv⟩
  intro a b hB
  filter_upwards [hd.eventually (eventually_gt_atTop (-a))] with k hk s hs
  exact ⟨by change -((P.depth k : ℝ) + 1) < s; linarith [hs.1], hB hs⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
