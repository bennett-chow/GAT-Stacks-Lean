/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.MeasureTheory.LocalizedQuadraticQuotient

/-! # Interior localization of the actual two-time secant -/
noncomputable section
open Set Filter
open scoped Topology
namespace MeasureTheory

private lemma support_shift_mem {η : ℝ → ℝ} (hs : HasCompactSupport η)
    {lo hi : ℝ} (hsub : tsupport η ⊆ Ioo lo hi) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ t ∈ tsupport η, t + h ∈ Icc lo hi := by
  apply hs.eventually_forall_of_forall_eventually
  intro t ht
  have hp := hsub ht
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), t), p.2 + p.1 ∈ Ioo lo hi :=
    (continuous_snd.add continuous_fst).continuousAt.eventually
      (by simpa only [Pi.add_apply, add_zero] using isOpen_Ioo.eventually_mem hp)
  exact hh.mono (fun _ h => ⟨h.1.le, h.2.le⟩)

/-- Compact interior localization retains the actual translated signed test and both time signs. -/
theorem localized_two_time_secant
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ}
    (J : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (G : ℝ × X → ℝ) (Z : ℝ × X → X)
    (admissible : X → Prop)
    (hsec : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : X,
      admissible x → admissible y →
      2 * J s x (Z (t, y) - Z (s, x)) ≤
        (G (t, y) - G (s, x)) + (G (t, x) - G (s, x)) -
          2 * (J t - J s) x (Z (t, y)))
    (u : ℝ → X) (hu : ∀ᵐ t ∂(volume : Measure ℝ), admissible (u t))
    (η : ℝ → ℝ) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) :
    let W : ℝ → X := fun t => Z (t, u t)
    let e : ℝ → ℝ := fun t => G (t, u t)
    let C : ℝ → ℝ → ℝ := fun h t =>
      (G (t + h, u t) - G (t, u t)) / h -
        2 * ((J (t + h) - J t) (u t) (W (t + h)) / h)
    ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
      2 * J t (u t) ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t) ≤ e (t + h) - e t + h * C h t := by
  intro W e C
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ t ∈ tsupport η, t + h ∈ Icc (0 : ℝ) T :=
    (support_shift_mem hηc hηs).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with h hh hne
  have hshift : ∀ᵐ t ∂(volume : Measure ℝ), admissible (u (t + h)) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu
  filter_upwards [hu, hshift] with t ht hth
  intro htη
  have htK : t ∈ Icc (0 : ℝ) T := ⟨(hηs htη).1.le, (hηs htη).2.le⟩
  rw [indicator_of_mem (hh t htη), indicator_of_mem htK]
  have hs := hsec t htK (t + h) (hh t htη) (u t) (u (t + h)) ht hth
  have heq : h * C h t = (G (t + h, u t) - G (t, u t)) -
      2 * (J (t + h) - J t) (u t) (W (t + h)) := by
    dsimp only [C]
    have hhne : h ≠ 0 := hne
    field_simp
  rw [heq]
  simpa only [W, e, add_sub_assoc] using hs

end MeasureTheory
