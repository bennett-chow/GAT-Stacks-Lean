/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
/-! # Padding actual point convergence along a subsequence
Fill indices outside a strict subsequence with any full sequence converging to
the same limit point. The padded sequence converges in the original correspondence
with the same retained set. Exceptional sets are padded together with the points.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
private theorem eventually_on_and_off_range {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {p : ℕ → Prop} (hx : ∀ᶠ n in atTop, (∀ k, κ k ≠ n) → p n)
    (hy : ∀ᶠ k in atTop, p (κ k)) : ∀ᶠ n in atTop, p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  obtain ⟨M, hM⟩ := eventually_atTop.mp hy
  refine eventually_atTop.mpr ⟨max N (κ M), fun n hn => ?_⟩
  by_cases hh : ∃ k, κ k = n
  · obtain ⟨k, rfl⟩ := hh
    exact hM k (hκ.le_iff_le.mp ((le_max_right _ _).trans hn))
  · exact hN n ((le_max_left _ _).trans hn) (not_exists.mp hh)

/-- Padding convergent subsequence points with convergent full-sequence points
preserves actual point convergence in the original correspondence and retained set. -/
theorem pointConvergesWithin_padSubseq
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) (z : (F none).SpaceTime)
    (xs : ∀ n, (F (some n)).SpaceTime) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (ys : ∀ k, (F (some (κ k))).SpaceTime) :
    let X : ∀ o, (F o).SpaceTime := fun o => match o with
      | none => z | some n => xs n
    let Y : ∀ o, (F (Option.map κ o)).SpaceTime := fun o => match o with
      | none => z | some k => ys k
    C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J →
    (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) J →
    let Z : ∀ o, (F o).SpaceTime := fun o => match o with
      | none => z | some n => padSubseq ys xs n
    C.PointConvergesWithin (fun o => (Z o).time) (fun o => (Z o).point) J := by
  intro X Y hx hy Z
  rw [Correspondence.pointConvergesWithin_iff] at hx hy ⊢
  refine ⟨?_, fun a b hab => ?_⟩
  · intro U hU
    apply eventually_on_and_off_range hκ
    · filter_upwards [hx.1 hU] with n hn hnot
      simpa only [Set.mem_preimage, Z, X, padSubseq_of_forall_ne ys xs hnot] using hn
    · filter_upwards [hy.1 hU] with k hk
      simpa only [Set.mem_preimage, Z, Y, Option.map_some, padSubseq_apply hκ] using hk
  · obtain ⟨hJ0, hJn, E, hE, hgood, hvol, hW⟩ := hx.2 a b hab
    obtain ⟨_, hKn, K, hK, hgoodK, hvolK, hWK⟩ := hy.2 a b hab
    let G : ℕ → Set ℝ := padSubseq (κ := κ) K E
    refine ⟨hJ0, ?_, G, ?_, ?_, ?_, ?_⟩
    · apply eventually_on_and_off_range hκ
      · filter_upwards [hJn] with n hn hnot
        simpa only [Set.mem_preimage, Z, X, padSubseq_of_forall_ne ys xs hnot] using hn
      · filter_upwards [hKn] with k hk
        simpa only [Set.mem_preimage, Z, Y, Option.map_some, padSubseq_apply hκ] using hk
    · intro n
      by_cases hh : ∃ k, κ k = n
      · obtain ⟨k, rfl⟩ := hh
        simpa only [G, padSubseq_apply hκ] using hK k
      · simpa only [G, padSubseq_of_forall_ne K E (not_exists.mp hh)] using hE n
    · apply eventually_on_and_off_range hκ
      · filter_upwards [hgood] with n hn hnot
        simpa only [Z, X, G, padSubseq_of_forall_ne ys xs hnot,
          padSubseq_of_forall_ne K E hnot] using hn
      · filter_upwards [hgoodK] with k hk
        simpa only [Z, Y, G, Option.map_some, Option.map_none,
          Correspondence.commonTimes, Correspondence.reindex, Correspondence.restrictTime,
          padSubseq_apply hκ] using hk
    · intro U hU
      apply eventually_on_and_off_range hκ
      · filter_upwards [hvol hU] with n hn hnot
        simpa only [Set.mem_preimage, G, padSubseq_of_forall_ne K E hnot] using hn
      · filter_upwards [hvolK hU] with k hk
        simpa only [Set.mem_preimage, G, padSubseq_apply hκ] using hk
    · intro ε hε
      let C' := C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)
      let W (n : ℕ) (w : (F (some n)).SpaceTime) (V : Set ℝ) : Prop :=
        ∀ (t : ℝ) (hn : t ∈ I (some n) ∩ Iio (w.time : ℝ))
          (h₀ : t ∈ I none ∩ Iio (z.time : ℝ)) (hc : t ∈ C'.commonTimes (some n) none),
          t ∉ V →
          (((F (some n)).kernelProbability ⟨t, hn.1⟩ w.time hn.2.le w.point).map
            (C'.embedding (some n) ⟨t, hc.1⟩)).wassersteinOnePrimal
          (((F none).kernelProbability ⟨t, h₀.1⟩ z.time h₀.2.le z.point).map
            (C'.embedding none ⟨t, hc.2⟩)) ≤ ε
      apply eventually_on_and_off_range hκ
      · filter_upwards [hW ε hε] with n hn hnot
        change W n (padSubseq ys xs n) (padSubseq K E n)
        rw [padSubseq_of_forall_ne ys xs hnot, padSubseq_of_forall_ne K E hnot]
        exact hn
      · filter_upwards [hWK ε hε] with k hk
        change W (κ k) (padSubseq ys xs (κ k)) (padSubseq K E (κ k))
        rw [padSubseq_apply hκ ys xs, padSubseq_apply hκ K E]
        exact hk
end Bamler.MetricFlow.SmoothConvergence
