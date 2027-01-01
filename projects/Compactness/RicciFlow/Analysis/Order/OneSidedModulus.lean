/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.OneSidedSequence
import Mathlib.Tactic.Linarith
/-! # Ordered moduli and one-sided convergence
An approximate monotonicity estimate upgrades a single convergent sequence
from each accumulating side to continuity on an arbitrary real time subset.
-/
open Set Filter
open scoped Topology
namespace Filter
/-- An ordered one-sided modulus upgrades one approaching left sequence to the
full strict left limit on an arbitrary real subset. -/
theorem tendsto_left_of_sequence_of_order_modulus
    {S : Set ℝ} (f : S → ℝ) (ω : ℝ → ℝ) (hω : Monotone ω)
    (hωc : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hbound : ∀ s t : S, s ≤ t → f s ≤ f t + ω ((t : ℝ) - s))
    (t₀ : S) (u : ℕ → S) (hu_lt : ∀ n, u n < t₀)
    (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)))
    (hfu : Tendsto (fun n => f (u n)) atTop (𝓝 (f t₀))) :
    Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ))) (𝓝 (f t₀)) := by
  let l := comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ))
  have ht : Tendsto (fun t : S => (t : ℝ)) l (𝓝 (t₀ : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hlt : ∀ᶠ t : S in l, t < t₀ :=
    tendsto_comap.eventually self_mem_nhdsWithin
  have hw : Tendsto (fun n => ω ((t₀ : ℝ) - u n)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => (t₀ : ℝ) - u n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (t₀ : ℝ))).sub hu
    simpa only [Function.comp_def, hω0] using hωc.tendsto.comp hz
  have hw' : Tendsto (fun t : S => ω ((t₀ : ℝ) - t)) l (𝓝 0) := by
    have hz : Tendsto (fun t : S => (t₀ : ℝ) - t) l (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (t₀ : ℝ))).sub ht
    simpa only [Function.comp_def, hω0] using hωc.tendsto.comp hz
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hseq : Tendsto (fun n => f (u n) - ω ((t₀ : ℝ) - u n))
        atTop (𝓝 (f t₀)) := by simpa only [sub_zero] using hfu.sub hw
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hseq).1 a ha).exists
    have he : ∀ᶠ t : S in l, (u n : ℝ) < t :=
      (tendsto_order.mp ht).1 (u n) (hu_lt n)
    filter_upwards [he, hlt] with t hnt htt
    have hb := hbound (u n) t hnt.le
    have hm := hω (show (t : ℝ) - u n ≤ (t₀ : ℝ) - u n from
      sub_le_sub_right (show (t : ℝ) ≤ t₀ from htt.le) _)
    linarith
  · intro b hb
    have hup : Tendsto (fun t : S => f t₀ + ω ((t₀ : ℝ) - t)) l (𝓝 (f t₀)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := f t₀)).add hw'
    filter_upwards [(tendsto_order.mp hup).2 b hb, hlt] with t htb htt
    exact lt_of_le_of_lt (hbound t t₀ htt.le) htb
end Filter

namespace Filter
/-- The right-sided counterpart of the ordered sequence criterion. -/
theorem tendsto_right_of_sequence_of_order_modulus
    {S : Set ℝ} (f : S → ℝ) (ω : ℝ → ℝ) (hω : Monotone ω)
    (hωc : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hbound : ∀ s t : S, s ≤ t → f s ≤ f t + ω ((t : ℝ) - s))
    (t₀ : S) (u : ℕ → S) (hu_gt : ∀ n, t₀ < u n)
    (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)))
    (hfu : Tendsto (fun n => f (u n)) atTop (𝓝 (f t₀))) :
    Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ))) (𝓝 (f t₀)) := by
  let l := comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ))
  have ht : Tendsto (fun t : S => (t : ℝ)) l (𝓝 (t₀ : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hgt : ∀ᶠ t : S in l, t₀ < t :=
    tendsto_comap.eventually self_mem_nhdsWithin
  have hw : Tendsto (fun n => ω ((u n : ℝ) - t₀)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => (u n : ℝ) - t₀) atTop (𝓝 0) := by
      simpa only [sub_self] using hu.sub (tendsto_const_nhds (x := (t₀ : ℝ)))
    simpa only [Function.comp_def, hω0] using hωc.tendsto.comp hz
  have hw' : Tendsto (fun t : S => ω ((t : ℝ) - t₀)) l (𝓝 0) := by
    have hz : Tendsto (fun t : S => (t : ℝ) - t₀) l (𝓝 0) := by
      simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := (t₀ : ℝ)))
    simpa only [Function.comp_def, hω0] using hωc.tendsto.comp hz
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hlow : Tendsto (fun t : S => f t₀ - ω ((t : ℝ) - t₀)) l (𝓝 (f t₀)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := f t₀)).sub hw'
    filter_upwards [(tendsto_order.mp hlow).1 a ha, hgt] with t hat htt
    have hb := hbound t₀ t htt.le
    linarith
  · intro b hb
    have hseq : Tendsto (fun n => f (u n) + ω ((u n : ℝ) - t₀))
        atTop (𝓝 (f t₀)) := by simpa only [add_zero] using hfu.add hw
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hseq).2 b hb).exists
    have he : ∀ᶠ t : S in l, (t : ℝ) < u n :=
      (tendsto_order.mp ht).2 (u n) (hu_gt n)
    filter_upwards [he, hgt] with t hnt htt
    have hbt := hbound t (u n) hnt.le
    have hm := hω (show (u n : ℝ) - t ≤ (u n : ℝ) - t₀ from
      sub_le_sub_left (show (t₀ : ℝ) ≤ t from htt.le) _)
    linarith
end Filter

namespace Filter
/-- The ordered modulus makes one converging sequence on each accumulating side a
complete continuity criterion. -/
theorem continuousAt_iff_sequences_of_order_modulus
    {S : Set ℝ} (f : S → ℝ) (ω : ℝ → ℝ) (hω : Monotone ω)
    (hωc : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hbound : ∀ s t : S, s ≤ t → f s ≤ f t + ω ((t : ℝ) - s))
    (t₀ : S) :
    ContinuousAt f t₀ ↔
      HasLeftConvergentSequence f t₀ (f t₀) ∧
      HasRightConvergentSequence f t₀ (f t₀) := by
  rw [continuousAt_iff_tendsto_sides_subtype_real]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨hl.hasLeftConvergentSequence, hr.hasRightConvergentSequence⟩
  · rintro ⟨hl, hr⟩
    constructor
    · rcases hl with hl | ⟨u, hu, hut, huf⟩
      · rw [hl]
        exact tendsto_bot
      · exact tendsto_left_of_sequence_of_order_modulus f ω hω hωc hω0 hbound t₀ u hu hut huf
    · rcases hr with hr | ⟨u, hu, hut, huf⟩
      · rw [hr]
        exact tendsto_bot
      · exact tendsto_right_of_sequence_of_order_modulus f ω hω hωc hω0 hbound t₀ u hu hut huf
end Filter
