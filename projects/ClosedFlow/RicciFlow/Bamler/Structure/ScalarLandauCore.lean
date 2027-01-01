/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The scalar Landau inequality on an interval (pure real analysis)

If `f' = f₁` and `f₁' = f₂` on `[0, τ]` (two-sided derivatives), `|f| ≤ η` and `|f₂| ≤ K`
there, then `|f₁ 0| ≤ 2 √(η K) + 4 η / τ` (`scalarLandau_core`).

Route: monotonicity of `K s ∓ f₁ s` and of `K s² / 2 ∓ (f s - f 0 - s f₁ 0)` on `[0, σ]`
gives `σ |f₁ 0| ≤ 2 η + K σ² / 2` for `σ ∈ (0, τ]` (`scalarLandau_taylor`); then take
`σ = 2 √(η K) / K` when this is `≤ τ`, and `σ = τ` otherwise. The case `η = 0` uses
`σ = min τ (|f₁ 0| / K)`.
-/

set_option autoImplicit false
open Set

namespace RicciFlow.Bamler.Structure

/-- A function with a nonnegative (two-sided) derivative on `[0, σ]` satisfies
`φ 0 ≤ φ σ`. -/
theorem scalarLandau_le_of_deriv_nonneg {φ φ' : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hφ : ∀ t ∈ Icc 0 σ, HasDerivAt φ (φ' t) t) (hφ' : ∀ t ∈ Icc 0 σ, 0 ≤ φ' t) :
    φ 0 ≤ φ σ := by
  have hmono : MonotoneOn φ (Icc 0 σ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 σ)
      (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hφ' t (interior_subset ht))
  exact hmono (left_mem_Icc.2 hσ) (right_mem_Icc.2 hσ) hσ

/-- The second-order Taylor bound: `σ |f₁ 0| ≤ 2 η + K σ² / 2`. -/
theorem scalarLandau_taylor (f f₁ f₂ : ℝ → ℝ) (σ η K : ℝ) (hσ : 0 < σ)
    (hf : ∀ t ∈ Icc 0 σ, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc 0 σ, HasDerivAt f₁ (f₂ t) t)
    (hη : ∀ t ∈ Icc 0 σ, |f t| ≤ η) (hK : ∀ t ∈ Icc 0 σ, |f₂ t| ≤ K) :
    σ * |f₁ 0| ≤ 2 * η + K * σ ^ 2 / 2 := by
  have hsub : ∀ t ∈ Icc (0 : ℝ) σ, Icc 0 t ⊆ Icc 0 σ :=
    fun t ht ↦ Icc_subset_Icc le_rfl ht.2
  have h1 : ∀ t ∈ Icc 0 σ, |f₁ t - f₁ 0| ≤ K * t := by
    intro t ht
    have hup : K * 0 - f₁ 0 ≤ K * t - f₁ t :=
      scalarLandau_le_of_deriv_nonneg (φ := fun s ↦ K * s - f₁ s)
        (φ' := fun s ↦ K - f₂ s) ht.1
        (fun s hs ↦ (((hasDerivAt_id' s).const_mul K).sub
          (hf₁ s (hsub t ht hs))).congr_deriv (by ring))
        (fun s hs ↦ by
          have := (abs_le.1 (hK s (hsub t ht hs))).2
          linarith)
    have hlo : K * 0 + f₁ 0 ≤ K * t + f₁ t :=
      scalarLandau_le_of_deriv_nonneg (φ := fun s ↦ K * s + f₁ s)
        (φ' := fun s ↦ K + f₂ s) ht.1
        (fun s hs ↦ (((hasDerivAt_id' s).const_mul K).add
          (hf₁ s (hsub t ht hs))).congr_deriv (by ring))
        (fun s hs ↦ by
          have := (abs_le.1 (hK s (hsub t ht hs))).1
          linarith)
    rw [abs_le]
    constructor <;> linarith
  have hσI : σ ∈ Icc 0 σ := right_mem_Icc.2 hσ.le
  have h0I : (0 : ℝ) ∈ Icc 0 σ := left_mem_Icc.2 hσ.le
  have hA : K / 2 * (0 * 0) - f 0 + 0 * f₁ 0 ≤ K / 2 * (σ * σ) - f σ + σ * f₁ 0 :=
    scalarLandau_le_of_deriv_nonneg (φ := fun s ↦ K / 2 * (s * s) - f s + s * f₁ 0)
      (φ' := fun s ↦ K * s - f₁ s + f₁ 0) hσ.le
      (fun s hs ↦ (((((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul (K / 2)).sub
        (hf s hs)).add ((hasDerivAt_id' s).mul_const (f₁ 0))).congr_deriv (by ring))
      (fun s hs ↦ by
        have := (abs_le.1 (h1 s hs)).2
        linarith)
  have hB : K / 2 * (0 * 0) + f 0 - 0 * f₁ 0 ≤ K / 2 * (σ * σ) + f σ - σ * f₁ 0 :=
    scalarLandau_le_of_deriv_nonneg (φ := fun s ↦ K / 2 * (s * s) + f s - s * f₁ 0)
      (φ' := fun s ↦ K * s + f₁ s - f₁ 0) hσ.le
      (fun s hs ↦ (((((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul (K / 2)).add
        (hf s hs)).sub ((hasDerivAt_id' s).mul_const (f₁ 0))).congr_deriv (by ring))
      (fun s hs ↦ by
        have := (abs_le.1 (h1 s hs)).1
        linarith)
  have hfσ := abs_le.1 (hη σ hσI)
  have hf0 := abs_le.1 (hη 0 h0I)
  rcases abs_cases (f₁ 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

/-- **The scalar Landau inequality on an interval.** -/
theorem scalarLandau_core (f f₁ f₂ : ℝ → ℝ) (τ η K : ℝ) (hτ : 0 < τ)
    (hf : ∀ t ∈ Icc 0 τ, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc 0 τ, HasDerivAt f₁ (f₂ t) t)
    (hη : ∀ t ∈ Icc 0 τ, |f t| ≤ η) (hK : ∀ t ∈ Icc 0 τ, |f₂ t| ≤ K) :
    |f₁ 0| ≤ 2 * Real.sqrt (η * K) + 4 * η / τ := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ.le
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0 h0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 h0)
  have hT : ∀ σ, 0 < σ → σ ≤ τ → σ * |f₁ 0| ≤ 2 * η + K * σ ^ 2 / 2 := by
    intro σ hσ hστ
    have hs : Icc 0 σ ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hστ
    exact scalarLandau_taylor f f₁ f₂ σ η K hσ (fun t ht ↦ hf t (hs ht))
      (fun t ht ↦ hf₁ t (hs ht)) (fun t ht ↦ hη t (hs ht)) (fun t ht ↦ hK t (hs ht))
  set a := |f₁ 0| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set r := Real.sqrt (η * K) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = η * K := Real.sq_sqrt (mul_nonneg hη0 hK0)
  have h24 : 2 * η / τ ≤ 4 * η / τ := by
    gcongr ?_ / τ
    linarith
  have h4 : 0 ≤ 4 * η / τ := by positivity
  have hτb := hT τ hτ le_rfl
  rcases hK0.eq_or_lt with hK0' | hKpos
  · -- `K = 0`: take `σ = τ`.
    rw [← hK0'] at hτb
    have : a ≤ 2 * η / τ := by
      rw [le_div_iff₀ hτ]
      linarith
    linarith
  rcases hη0.eq_or_lt with hη0' | hηpos
  · -- `η = 0`: then `f₁ 0 = 0`.
    have : a ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set σ := min τ (a / K) with hσdef
      have hσ : 0 < σ := lt_min hτ (div_pos hpos hKpos)
      have hKσ : σ * K ≤ a := (le_div_iff₀ hKpos).1 (min_le_right _ _)
      have h := hT σ hσ (min_le_left _ _)
      rw [← hη0'] at h
      have h' := mul_le_mul_of_nonneg_right hKσ hσ.le
      nlinarith [mul_pos hσ hpos]
    linarith
  have hrpos : 0 < r := Real.sqrt_pos.2 (mul_pos hηpos hKpos)
  by_cases hcase : 2 * r ≤ K * τ
  · -- `σ = 2 r / K`.
    set σ := 2 * r / K with hσdef
    have hσ : 0 < σ := by positivity
    have hστ : σ ≤ τ := by
      rw [div_le_iff₀ hKpos]
      linarith
    have hKσ : K * σ = 2 * r := by
      rw [hσdef]
      field_simp
    have h := mul_le_mul_of_nonneg_left (hT σ hσ hστ) hKpos.le
    have e1 : K * (σ * a) = 2 * r * a := by rw [← mul_assoc, hKσ]
    have e2 : K * (2 * η + K * σ ^ 2 / 2) = 4 * r ^ 2 := by
      have : K * (2 * η + K * σ ^ 2 / 2) = 2 * (η * K) + (K * σ) ^ 2 / 2 := by ring
      rw [this, hKσ, ← hr2]
      ring
    rw [e1, e2] at h
    have : a ≤ 2 * r := by nlinarith
    linarith
  · -- `σ = τ`.
    push Not at hcase
    have hlt := mul_lt_mul_of_pos_right hcase hτ
    have : a - r ≤ 2 * η / τ := by
      rw [le_div_iff₀ hτ]
      nlinarith
    linarith

end RicciFlow.Bamler.Structure
