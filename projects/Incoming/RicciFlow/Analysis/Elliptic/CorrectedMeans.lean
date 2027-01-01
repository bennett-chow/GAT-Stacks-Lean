/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.UpperMeshTrace

/-! # Submean inequalities in a local background potential

Use one primitive for a background dominating the evolving classes.
The averages can be centered at moving points and must stay uniformly
dominated on the chosen neighborhood. Neither the radius nor that
bound has to remain fixed as the requested accuracy changes.
-/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X K T : Type*} [MeasurableSpace X] [TopologicalSpace K] {p : Filter T}
  {q : X → K} {ρ : Measure X} {v : X → ℝ} {u : T → ℕ → X → ℝ}

/-- Local averages for the corrected functions in arbitrarily small
patches. The common local primitive only has to be continuous at
the point around which the patch is chosen. -/
def HasCorrectedMeans (p : Filter T) (q : X → K) (ρ : Measure X)
    (u : T → ℕ → X → ℝ) : Prop :=
  ∀ y : K, ∃ φ : K → ℝ, ContinuousAt φ y ∧
    ∀ O ∈ 𝓝 y, ∃ W ∈ 𝓝 y, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ a in p, ∀ i x, q x ∈ W → ∃ σ : Measure X, IsProbabilityMeasure σ ∧
        (∀ A : Set X, σ.real A ≤ C * ρ.real A) ∧ (∀ᵐ z ∂σ, q z ∈ O) ∧
        Integrable (u a i) σ ∧ Integrable (φ ∘ q) σ ∧
        u a i x + φ (q x) ≤ ∫ z, u a i z + φ (q z) ∂σ

/-- Restrict the patch using continuity of the initial value and
of the primitive. Subtract the primitive at the center after taking
the average. -/
theorem HasCorrectedMeans.trace_means (data : HasCorrectedMeans p q ρ u)
    (init : ∃ f : K → ℝ, Continuous f ∧ v = f ∘ q) : HasTraceMeans p q ρ v u := by
  obtain ⟨f, cf, rfl⟩ := init
  intro d hd y
  obtain ⟨φ, cp, patches⟩ := data y
  let O := {z | |f z - f y| < d / 2} ∩ {z | |φ z - φ y| < d / 2}
  have near : O ∈ 𝓝 y := by
    have h (g : K → ℝ) (cg : ContinuousAt g y) : {z | |g z - g y| < d / 2} ∈ 𝓝 y := by
      simpa only [Metric.ball, Real.dist_eq, preimage_ofPred_eq] using
        cg.preimage_mem_nhds (Metric.ball_mem_nhds (g y) (half_pos hd))
    exact inter_mem (h f cf.continuousAt) (h φ cp)
  obtain ⟨W, hw, C, hc, means⟩ := patches O near
  refine ⟨W ∩ O, inter_mem hw near, C, hc, ?_⟩
  filter_upwards [means] with a h
  rintro i x ⟨hx, here⟩
  obtain ⟨σ, prob, dom, small, iu, ip, mean⟩ := h i x hx
  have osc (g : K → ℝ) (hg : ∀ z ∈ O, |g z - g y| < d / 2) :
      ∀ᵐ z ∂σ, (g ∘ q) z ≤ (g ∘ q) x + d := by
    filter_upwards [small] with z hz
    simp only [Function.comp_apply]
    linarith [(abs_lt.mp (hg _ hz)).2, (abs_lt.mp (hg _ here)).1]
  refine ⟨σ, prob, dom, osc f (fun _ hz => hz.1), iu, ?_⟩
  have up := integral_mono_ae ip (integrable_const _) (osc φ (fun _ hz => hz.2))
  rw [integral_const, probReal_univ, one_smul] at up
  have add := integral_add iu ip
  simp only [Function.comp_apply] at add up
  rw [add] at mean
  linarith

end MeasureTheory
