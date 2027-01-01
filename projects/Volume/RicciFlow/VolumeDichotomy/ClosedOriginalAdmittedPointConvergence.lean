/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr

/-! # Forward point convergence on the expanding original time domains

On each fixed compact interval, eventually both rows contain the interval.
The exceptional sets, retained times and ambient kernel estimates then pass
to the restricted correspondence with the same points.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open scoped Topology Manifold ContDiff
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Restrict a convergent family of admitted poles to row-dependent time domains.
Every retained time on each tested interval is still retained. -/
theorem originalVaryingRows_pointConvergesWithin_of_admitted
    {I U : Option ℕ → Set ℝ} {A J : Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hU : ∀ o, U o ⊆ I o) (hA : U none ⊆ A)
    (T : ∀ o, ((P o).restrict (hU o)).times)
    (x : ∀ o, ((P o).restrict (hU o)).flow.Slice (T o))
    (hcover : ∀ a b : ℝ, Icc a b ⊆ U none → ∀ᶠ k in atTop, Icc a b ⊆ U (some k))
    (hx : C.PointConvergesWithin (fun o => ⟨T o, (T o).2.2⟩) x J) :
    (originalRestrictedRowCorrespondence P C hU hA).PointConvergesWithin T x J := by
  replace hx := (C.pointConvergesWithin_iff _ _ _).mp hx
  refine (Correspondence.pointConvergesWithin_iff _ _ _ _).mpr ⟨hx.1, fun a b hab => ?_⟩
  let B := Icc a b
  have hB : B ⊆ U none := fun s hs => (hab hs).1.1
  have hBn := hcover a b hB
  have hpast (o : Option ℕ) (hu : B ⊆ U o) :
      ((((P o).restrict (hU o)).times ∩ Iio (T o : ℝ)) ∩ (U none ∩ B)) =
        (((P o).times ∩ Iio (T o : ℝ)) ∩ (A ∩ B)) := by
    ext s
    exact ⟨fun hs => ⟨⟨hs.1.1.2, hs.1.2⟩, hA hs.2.1, hs.2.2⟩,
      fun hs => ⟨⟨⟨hu hs.2.2, hs.1.1⟩, hs.1.2⟩, hB hs.2.2, hs.2.2⟩⟩
  have liftTime (o : Option ℕ) {s : ℝ} (hs : s ∈ C.times o) (hu : s ∈ U o) (hb : s ∈ B) :
      s ∈ ((originalRestrictedRowCorrespondence P C hU hA).restrictTime
        (inter_subset_left : U none ∩ B ⊆ U none)).times o :=
    ⟨⟨⟨hs, hu, C.subset_domain o hs⟩, hB hb⟩, hB hb, hb⟩
  obtain ⟨h₀, h₁, exc, hexc, hgood, hvol, hw⟩ :=
    hx.2 a b (fun s hs => ⟨(hab hs).1.2, (hab hs).2⟩)
  refine ⟨fun s hs => ⟨⟨hB hs.2, (h₀ hs).1⟩, (h₀ hs).2⟩, ?_, exc,
    fun k => ⟨(hexc k).1, fun s hs => ⟨hB ((hexc k).2 hs).2, ((hexc k).2 hs).2⟩⟩,
    ?_, hvol, ?_⟩
  · filter_upwards [h₁, hBn] with k hk hu s hs
    exact ⟨⟨hu hs.2, (hk hs).1⟩, (hk hs).2⟩
  · filter_upwards [hgood, hBn] with k hk hu
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      have H := hk.1 ⟨hs.1, hs.2.1.2, hs.2.2⟩
      exact ⟨(hpast (some k) hu).symm ▸ H.1, H.2⟩
    · rw [hpast (some k) hu, hpast none hB]
      exact hk.2.1
    · intro s hs
      have H := hk.2.2 ⟨hpast none hB ▸ hs.1, hs.2⟩
      exact ⟨liftTime _ H.1.1 (hu hs.1.2.2) hs.1.2.2,
        liftTime _ H.2.1 (hB hs.1.2.2) hs.1.2.2⟩
  · intro ε hε
    filter_upwards [hw ε hε] with k hk
    intro s hs ht hc he
    exact hk s ⟨hs.1.2, hs.2⟩ ⟨ht.1.2, ht.2⟩
      ⟨⟨hc.1.1.1.1, hA hc.1.2.1, hc.1.2.2⟩, ⟨hc.2.1.1.1, hA hc.2.2.1, hc.2.2.2⟩⟩ he

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A prescribed convergent family with an interior limit has representatives
in the full strict-past comparison. They agree with the originals at the limit
and on every sufficiently late row, including for varying pole times. -/
theorem exists_original_strict_past_admitted_points
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (X : ∀ o, (P.poleRows (o.map σ)).flow.SpaceTime)
    {J : Set ℝ} (hx : (P.comparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) J)
    (ht : ((X none).time : ℝ) < h) :
    ∃ z : ∀ o, (P.originalOpenPairs (o.map σ)).flow.SpaceTime,
      P.originalOpenPoint none (z none) = X none ∧
      (∀ᶠ k in atTop, P.originalOpenPoint (some (σ k)) (z (some k)) = X (some k)) ∧
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (z o).time) (fun o => (z o).point) J := by
  classical
  let Z₀ : (P.originalOpenPairs none).flow.SpaceTime :=
    ⟨⟨(X none).time, ht, (X none).time.2⟩, (X none).point⟩
  have fallback (k : ℕ) : (-1/2 : ℝ) ∈ (P.originalOpenPairs (some (σ k))).times := by
    have hd := Nat.cast_nonneg (α := ℝ) (P.depth (σ k))
    change (-1/2 : ℝ) ∈ Ioo (-((P.depth (σ k) : ℝ) + 1)) h ∩
      Icc (-((P.depth (σ k) : ℝ) + 1)) h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let z (o : Option ℕ) : (P.originalOpenPairs (o.map σ)).flow.SpaceTime := by
    cases o with
    | none => exact Z₀
    | some k =>
      exact if hu : ((X (some k)).time : ℝ) ∈ P.originalOpenTimes (some (σ k)) then
        ⟨⟨(X (some k)).time, hu, (X (some k)).time.2⟩, (X (some k)).point⟩
      else ⟨⟨_, fallback k⟩, Classical.choice
        ((P.originalOpenPairs (some (σ k))).nonempty_slice ⟨_, fallback k⟩)⟩
  have hd : Tendsto (fun k => (P.depth (σ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  let a : ℝ := (X none).time - 1
  have hT := hx.1.eventually (isOpen_Ioo.mem_nhds (show ((X none).time : ℝ) ∈ Ioo a h from
    ⟨by dsimp only [a]; linarith, ht⟩))
  have hlate : ∀ᶠ k in atTop, P.originalOpenPoint (some (σ k)) (z (some k)) = X (some k) := by
    filter_upwards [hT, hd.eventually (eventually_gt_atTop (-a))] with k hk hdep
    have hu : ((X (some k)).time : ℝ) ∈ P.originalOpenTimes (some (σ k)) :=
      ⟨by change -((P.depth (σ k) : ℝ) + 1) < _; linarith [hk.1], hk.2⟩
    simp only [z, dite_eq_left hu]
    rfl
  let w o := P.originalOpenPoint (o.map σ) (z o)
  have h₀ : w none = X none := rfl
  have hconv := hx.congr_eventually (x := X) (y := w) h₀.symm (hlate.mono fun _ e => e.symm)
  refine ⟨z, h₀, hlate, originalVaryingRows_pointConvergesWithin_of_admitted
    (fun o => P.poleRows (o.map σ)) (P.comparison.reindex (Option.map σ))
    (fun o => P.originalOpenTimes_subset (o.map σ)) (hA := Iio_subset_Iic_self)
    (fun o => (z o).time) (fun o => (z o).point) ?_ hconv⟩
  intro a b hB
  filter_upwards [hd.eventually (eventually_gt_atTop (-a))] with k hk s hs
  exact ⟨by change -((P.depth (σ k) : ℝ) + 1) < s; linarith [hs.1], hB hs⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
