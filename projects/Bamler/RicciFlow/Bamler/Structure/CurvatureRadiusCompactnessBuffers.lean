/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence

/-! # Uniform source time buffers for the curvature-radius compactness argument

An earlier limit time and an eventually admitted original entropy anchor give
one source slab with a positive waiting buffer. Its initial time need not be
admitted in the limit: the original anchor can be its excluded left endpoint.
No entropy, volume or spatial geometry assumption enters this interval lemma.
-/

set_option autoImplicit false
open Set Filter
open scoped NNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence

/-- Compact-time convergence and an admitted source anchor produce uniform
waiting parameters and an eventual source slab, even if the anchor is absent
from the limit time interval. -/
theorem Setting.exists_uniform_source_slab_with_waiting_buffer
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A J : Set ℝ} {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    {H : ℝ≥0} (hS : Setting P C J H) {T τ₀ : ℝ} (m₀ : ℝ≥0)
    (hT : T ∈ (P none).times) (hbase : T - m₀ ∈ (P none).times)
    (hτ₀ : 0 < τ₀) (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (P (some k)).times) :
    ∃ m₁ δ : ℝ≥0, ∃ a₀ : ℝ,
      m₀ < m₁ ∧ 0 < δ ∧ (δ : ℝ) ≤ τ₀ ∧
      T - m₁ ∈ (P none).times ∧ a₀ ≤ T - m₁ - 2 * δ ∧ a₀ ≤ T - τ₀ ∧
      ∀ᶠ k in atTop, Icc a₀ T ⊆ (P (some k)).times := by
  obtain ⟨s, hs, hsbase⟩ := hS.leftOpen none (T - m₀) ((P none).subset hbase)
  have hsP : s ∈ (P none).times := hS.fullyDefined none hs
  have hm₀ : (0 : ℝ) ≤ m₀ := m₀.coe_nonneg
  let m₁ : ℝ≥0 := ⟨((T - s) + m₀) / 2, by linarith⟩
  have hm : m₀ < m₁ := by change (m₀ : ℝ) < ((T - s) + m₀) / 2; linarith
  have hm₁ : (m₁ : ℝ) < T - s := by
    change ((T - s) + m₀) / 2 < T - s
    linarith
  have hδreal : 0 < min (τ₀ / 2) ((T - s - m₁) / 4) :=
    lt_min (half_pos hτ₀) (by linarith)
  let δ : ℝ≥0 := ⟨min (τ₀ / 2) ((T - s - m₁) / 4), hδreal.le⟩
  have hδ : 0 < δ := hδreal
  have hδτ : (δ : ℝ) ≤ τ₀ / 2 := min_le_left _ _
  have hδs : (δ : ℝ) ≤ (T - s - m₁) / 4 := min_le_right _ _
  let b₀ : ℝ := T - m₁ - 2 * δ
  have hsb : s ≤ b₀ := by dsimp only [b₀]; linarith
  have hbT : b₀ ≤ T := by
    dsimp only [b₀]
    linarith only [m₁.coe_nonneg, δ.coe_nonneg]
  have hb : b₀ ∈ (P none).times :=
    (hS.ordConnected_times none).out hsP hT ⟨hsb, hbT⟩
  have hbase₁ : T - m₁ ∈ (P none).times :=
    (hS.ordConnected_times none).out hsP hT
      ⟨by linarith only [hm₁], sub_le_self _ m₁.coe_nonneg⟩
  let a₀ := min (T - τ₀) b₀
  refine ⟨m₁, δ, a₀, hm, hδ, by linarith, hbase₁,
    min_le_right _ _, min_le_left _ _, ?_⟩
  have hwindow : Icc b₀ T ⊆ I none :=
    ((hS.ordConnected_times none).out hb hT).trans (P none).subset
  filter_upwards [hanchor, (hS.converges b₀ T hwindow).2.1] with k hka hk
  have hkb : b₀ ∈ (P (some k)).times :=
    hS.fullyDefined (some k) (hk.1 ⟨le_rfl, hbT⟩)
  have hkT : T ∈ (P (some k)).times :=
    hS.fullyDefined (some k) (hk.1 ⟨hbT, le_rfl⟩)
  have hka₀ : a₀ ∈ (P (some k)).times := by
    by_cases h : T - τ₀ ≤ b₀
    · simpa only [a₀, min_eq_left h] using hka
    · simpa only [a₀, min_eq_right (le_of_not_ge h)] using hkb
  exact (hS.ordConnected_times (some k)).out hka₀ hkT

end Bamler.MetricFlow.SmoothConvergence
