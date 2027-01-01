/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas

/-! # Point convergence on the untruncated original comparison

An interior pole only sees compact time intervals in its strict past. If
those intervals eventually lie in the expanding source windows, the actual
kernel comparisons, their exceptional sets and their Wasserstein bounds
also witness convergence of the very same points in the original family.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry
open scoped Topology Manifold ContDiff
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Reflection in the actual comparison on an exhausting family of source
domains. Pole times may vary and the retained set may be nonempty. -/
theorem originalVaryingRows_pointConvergesWithin {I U : Option ℕ → Set ℝ} {A J : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hU : ∀ o, U o ⊆ I o) (hA : U none ⊆ A)
    (T : ∀ o, ((P o).restrict (hU o)).times)
    (x : ∀ o, ((P o).restrict (hU o)).flow.Slice (T o))
    (hpast : (P none).times ∩ Iio (T none : ℝ) ⊆ U none)
    (hcover : ∀ a b : ℝ, Icc a b ⊆ (P none).times ∩ Iio (T none : ℝ) →
      ∀ᶠ n in atTop, Icc a b ⊆ U (some n))
    (h : (originalRestrictedRowCorrespondence P C hU hA).PointConvergesWithin T x J) :
    C.PointConvergesWithin (fun o => ⟨T o, (T o).2.2⟩) x J := by
  replace h := (Correspondence.pointConvergesWithin_iff _ _ _ _).mp h
  refine (Correspondence.pointConvergesWithin_iff _ _ _ _).mpr ⟨h.1, fun a b hab => ?_⟩
  let B := Icc a b
  have hB : B ⊆ U none := hab.trans hpast
  have hin : B ⊆ ((P none).restrict (hU none)).times ∩ Iio (T none : ℝ) :=
    fun s hs => ⟨⟨hB hs, (hab hs).1⟩, (hab hs).2⟩
  obtain ⟨h₁, h₂, exc, hm, hgood, hv, hw⟩ := h.2 a b hin
  refine ⟨fun s hs => ⟨(h₁ hs).1.2, (h₁ hs).2⟩,
    h₂.mono fun n hh s hs => ⟨(hh hs).1.2, (hh hs).2⟩, exc,
    fun n => ⟨(hm n).1, fun s hs => ⟨hA ((hm n).2 hs).1, ((hm n).2 hs).2⟩⟩,
    ?_, hv, ?_⟩
  · filter_upwards [hgood, hcover a b hab] with n hn hBn
    refine ⟨?_, ?_, ?_⟩
    · rintro s ⟨⟨hJ, hs⟩, hS, hst⟩
      obtain ⟨⟨⟨⟨_, hP⟩, hst'⟩, hA', hs'⟩, hE⟩ :=
        hn.1 ⟨⟨hJ, hs⟩, ⟨hB hs, hS⟩, hst⟩
      exact ⟨⟨⟨hP, hst'⟩, hA hA', hs'⟩, hE⟩
    · ext s
      constructor
      · rintro ⟨⟨⟨hS, hst⟩, _, hs⟩, hE⟩
        obtain ⟨⟨⟨⟨_, hP⟩, hst'⟩, hA', hs'⟩, hE'⟩ := (Set.ext_iff.mp hn.2.1 s).mp
          ⟨⟨⟨⟨hBn hs, hS⟩, hst⟩, hB hs, hs⟩, hE⟩
        exact ⟨⟨⟨hP, hst'⟩, hA hA', hs'⟩, hE'⟩
      · rintro ⟨⟨⟨hS, hst⟩, _, hs⟩, hE⟩
        obtain ⟨⟨⟨⟨_, hP⟩, hst'⟩, hA', hs'⟩, hE'⟩ := (Set.ext_iff.mp hn.2.1 s).mpr
          ⟨⟨⟨⟨hB hs, hS⟩, hst⟩, hB hs, hs⟩, hE⟩
        exact ⟨⟨⟨hP, hst'⟩, hA hA', hs'⟩, hE'⟩
    · rintro s ⟨⟨⟨hS, hst⟩, ha, hs⟩, hE⟩
      have hc := hn.2.2 ⟨⟨⟨⟨hB hs, hS⟩, hst⟩, hB hs, hs⟩, hE⟩
      exact ⟨⟨hc.1.1.1.1, ha, hs⟩, ⟨hc.2.1.1.1, ha, hs⟩⟩
  · intro ε hε
    filter_upwards [hw ε hε, hcover a b hab] with n hn hBn
    intro t ht₁ ht₀ hc hE
    have htB := hc.1.2.2
    have htarget := hB htB
    exact hn t ⟨⟨hBn htB, ht₁.1⟩, ht₁.2⟩ ⟨⟨htarget, ht₀.1⟩, ht₀.2⟩
      ⟨⟨⟨⟨hc.1.1, hBn htB, C.subset_domain _ hc.1.1⟩, htarget⟩, htarget, htB⟩,
        ⟨⟨⟨hc.2.1, htarget, C.subset_domain _ hc.2.1⟩, htarget⟩, htarget, htB⟩⟩ hE

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Forget only membership of the open time subdomain. This is the given
spacetime point in the original physical row, with its time and position. -/
abbrev originalOpenPoint (o : Option ℕ) (z : (P.originalOpenPairs o).flow.SpaceTime) :
    (P.poleRows o).flow.SpaceTime :=
  (((P.poleRows o).flow.restrictSpaceTimeEquiv
    (show (P.originalOpenPairs o).times ⊆ (P.poleRows o).times from inter_subset_right)) z).val

/-- A converging family in a reindexed ancient atlas converges in the
original closed-pole comparison on exactly those same rows, also for
varying pole times. -/
theorem original_strict_past_point_converges (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (z : ∀ o, (P.originalOpenPairs (o.map σ)).flow.SpaceTime) {J : Set ℝ}
    (hz : (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (z o).time) (fun o => (z o).point) J) :
    let w (o : Option ℕ) := P.originalOpenPoint (o.map σ) (z o)
    (P.comparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (w o).time) (fun o => (w o).point) J := by
  intro w
  refine originalVaryingRows_pointConvergesWithin (fun o => P.poleRows (o.map σ))
    (P.comparison.reindex (Option.map σ)) (fun o => P.originalOpenTimes_subset (o.map σ))
    (show P.originalOpenTimes none ⊆ Iic h from Iio_subset_Iic_self)
    (fun o => (z o).time) (fun o => (z o).point) ?_ ?_ hz
  · exact fun _ ht => ht.2.trans (show ((z none).time : ℝ) < h from (z none).time.2.1)
  · intro a b hab
    have hd : Tendsto (fun n => (P.depth (σ n) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
    filter_upwards [hd.eventually (eventually_gt_atTop (-a))] with n hn t ht
    exact ⟨by change -((P.depth (σ n) : ℝ) + 1) < t; linarith [ht.1],
      (hab ht).2.trans (show ((z none).time : ℝ) < h from (z none).time.2.1)⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
