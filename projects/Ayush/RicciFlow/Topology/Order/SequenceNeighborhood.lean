/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.OneSidedSequence
import Mathlib.Tactic.Linarith
/-! # Choosing time neighborhoods for strict-side sequence criteria
Discard isolated sides while retaining a neighborhood and every accumulating
side. This reconciles global side-existence triggers with local convergence.
-/
open Set Filter
open scoped Topology
namespace Filter
/-- If the strict left filter is empty, a time neighborhood has no earlier points. -/
theorem eventually_ge_of_comap_nhdsLT_eq_bot {S : Set ℝ} (t₀ : S)
    (h : comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ)) = ⊥) :
    ∀ᶠ t : S in 𝓝 t₀, t₀ ≤ t := by
  have hpre : (fun t : S => (t : ℝ)) ⁻¹' Iio (t₀ : ℝ) = Iio t₀ := by
    ext t
    rfl
  have hh : 𝓝[<] t₀ = ⊥ := by
    simpa only [nhdsWithin, nhds_subtype, comap_inf, comap_principal, hpre] using h
  have hempty : (∅ : Set S) ∈ 𝓝[<] t₀ := by rw [hh]; exact mem_bot
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hempty
  filter_upwards [hU] with t ht
  exact le_of_not_gt (fun hlt => hsub ⟨ht, hlt⟩)

/-- If the strict right filter is empty, a time neighborhood has no later points. -/
theorem eventually_le_of_comap_nhdsGT_eq_bot {S : Set ℝ} (t₀ : S)
    (h : comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ)) = ⊥) :
    ∀ᶠ t : S in 𝓝 t₀, t ≤ t₀ := by
  have hpre : (fun t : S => (t : ℝ)) ⁻¹' Ioi (t₀ : ℝ) = Ioi t₀ := by
    ext t
    rfl
  have hh : 𝓝[>] t₀ = ⊥ := by
    simpa only [nhdsWithin, nhds_subtype, comap_inf, comap_principal, hpre] using h
  have hempty : (∅ : Set S) ∈ 𝓝[>] t₀ := by rw [hh]; exact mem_bot
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hempty
  filter_upwards [hU] with t ht
  exact le_of_not_gt (fun hgt => hsub ⟨ht, hgt⟩)
end Filter

namespace Filter
/-- A reference time below every domain point leaves no strict left filter. -/
theorem comap_nhdsLT_eq_bot_of_forall_ge {S : Set ℝ} (t₀ : S)
    (h : ∀ t : S, t₀ ≤ t) :
    comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ)) = ⊥ := by
  have he : ∀ᶠ t : S in comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ)), t < t₀ :=
    tendsto_comap.eventually self_mem_nhdsWithin
  have hf := he.mono (fun t ht => (not_lt_of_ge (h t)) ht)
  exact eventually_false_iff_eq_bot.mp hf

/-- A reference time above every domain point leaves no strict right filter. -/
theorem comap_nhdsGT_eq_bot_of_forall_le {S : Set ℝ} (t₀ : S)
    (h : ∀ t : S, t ≤ t₀) :
    comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ)) = ⊥ := by
  have he : ∀ᶠ t : S in comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ)), t₀ < t :=
    tendsto_comap.eventually self_mem_nhdsWithin
  have hf := he.mono (fun t ht => (not_lt_of_ge (h t)) ht)
  exact eventually_false_iff_eq_bot.mp hf
end Filter

namespace Filter
/-- A convergent function admits a smaller time neighborhood on which each
nonempty strict side has an actual monotone convergence sequence. -/
theorem Tendsto.exists_restrict_with_strict_side_sequences
    {S : Set ℝ} {X : Type*} [TopologicalSpace X] {f : S → X} {t₀ : S} {a : X}
    (hf : Tendsto f (𝓝 t₀) (𝓝 a)) :
    ∃ (K : Set ℝ) (hKS : K ⊆ S) (_h₀ : (t₀ : ℝ) ∈ K),
      (∃ ε : ℝ, 0 < ε ∧ S ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ K) ∧
      ((∀ s : K, (t₀ : ℝ) ≤ s) ∨
        ∃ u : ℕ → K, StrictMono u ∧ (∀ n, (u n : ℝ) < t₀) ∧
          Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
          Tendsto (fun n => f ⟨u n, hKS (u n).property⟩) atTop (𝓝 a)) ∧
      ((∀ s : K, (s : ℝ) ≤ t₀) ∨
        ∃ u : ℕ → K, StrictAnti u ∧ (∀ n, (t₀ : ℝ) < u n) ∧
          Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
          Tendsto (fun n => f ⟨u n, hKS (u n).property⟩) atTop (𝓝 a)) := by
  let L : Prop := comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ)) = ⊥
  let R : Prop := comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ)) = ⊥
  let K : Set ℝ := {t | t ∈ S ∧ (L → (t₀ : ℝ) ≤ t) ∧ (R → t ≤ t₀)}
  have hKS : K ⊆ S := fun _ ht => ht.1
  have h₀ : (t₀ : ℝ) ∈ K := ⟨t₀.property, fun _ => le_rfl, fun _ => le_rfl⟩
  have hL : ∀ᶠ t : S in 𝓝 t₀, L → t₀ ≤ t := by
    by_cases hl : L
    · exact (eventually_ge_of_comap_nhdsLT_eq_bot t₀ hl).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hl h).elim
  have hR : ∀ᶠ t : S in 𝓝 t₀, R → t ≤ t₀ := by
    by_cases hr : R
    · exact (eventually_le_of_comap_nhdsGT_eq_bot t₀ hr).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hr h).elim
  have hnear : ∃ ε : ℝ, 0 < ε ∧ S ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ K := by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hL.and hR)
    refine ⟨ε, hε, fun t ht => ?_⟩
    have hd : dist (⟨t, ht.1⟩ : S) t₀ < ε := by
      change |t - (t₀ : ℝ)| < ε
      exact abs_lt.mpr ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
    exact ⟨ht.1, (hb hd).1, (hb hd).2⟩
  refine ⟨K, hKS, h₀, hnear, ?_, ?_⟩
  · by_cases hl : L
    · exact Or.inl fun s => s.property.2.1 hl
    · have hlim : Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ))) (𝓝 a) :=
        hf.mono_left (by rw [nhds_subtype]; exact comap_mono nhdsWithin_le_nhds)
      rcases (hasLeftConvergentSequence_iff_strictMono f t₀ a).mp
        hlim.hasLeftConvergentSequence with hbot | ⟨u, hmu, hu, hut, huf⟩
      · exact (hl hbot).elim
      · let v : ℕ → K := fun n => ⟨u n, (u n).property,
          fun h => (hl h).elim, fun _ => (hu n).le⟩
        exact Or.inr ⟨v, hmu, hu, hut, huf⟩
  · by_cases hr : R
    · exact Or.inl fun s => s.property.2.2 hr
    · have hlim : Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ))) (𝓝 a) :=
        hf.mono_left (by rw [nhds_subtype]; exact comap_mono nhdsWithin_le_nhds)
      rcases (hasRightConvergentSequence_iff_strictAnti f t₀ a).mp
        hlim.hasRightConvergentSequence with hbot | ⟨u, hmu, hu, hut, huf⟩
      · exact (hr hbot).elim
      · let v : ℕ → K := fun n => ⟨u n, (u n).property,
          fun _ => (hu n).le, fun h => (hr h).elim⟩
        exact Or.inr ⟨v, hmu, hu, hut, huf⟩
end Filter
