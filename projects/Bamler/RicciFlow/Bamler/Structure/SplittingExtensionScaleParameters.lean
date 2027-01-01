/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakToStrong

/-! # Uniform scale and error choices for extending a splitting map

The scale factor precedes the radial scale and time cutoff. The analytic
error tolerance is chosen only afterwards; no flow-dependent choices occur.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.Structure

/-- A target weak tolerance that permits the prescribed strong tolerance. -/
def splittingExtensionWeakTolerance (ε : ℝ) : ℝ :=
  min (min ε (1 / 2)) (weakToStrongSplittingThreshold ε)

/-- The weak tolerance is positive, at most one half, and below the actual
weak-to-strong threshold for the requested positive target tolerance. -/
theorem splittingExtensionWeakTolerance_spec {ε : ℝ} (hε : 0 < ε) :
    let η := splittingExtensionWeakTolerance ε
    η ∈ Ioc (0 : ℝ) (1 / 2) ∧ η ≤ ε ∧ η ≤ weakToStrongSplittingThreshold ε := by
  refine ⟨⟨?_, (min_le_left _ _).trans (min_le_right _ _)⟩,
    (min_le_left _ _).trans (min_le_left _ _), min_le_right _ _⟩
  exact lt_min (lt_min hε (by norm_num)) (weakToStrongSplittingThreshold_pos ε)

/-- The scale contraction depends only on dimension and the target weak tolerance. -/
def splittingExtensionScaleFactor (n : ℕ) (η : ℝ) : ℝ :=
  η ^ 3 / (1024 * ((n : ℝ) + 1) ^ 2)

/-- Positivity, the inner-band inclusion cap, and the exact scale budget. -/
theorem splittingExtensionScaleFactor_spec (n : ℕ) {η : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    let β := splittingExtensionScaleFactor n η
    β ∈ Ioc (0 : ℝ) η ∧ β ^ 2 ≤ η ∧
      1024 * ((n : ℝ) + 1) ^ 2 * β = η ^ 3 := by
  let β := splittingExtensionScaleFactor n η
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : (1 : ℝ) ≤ 1024 * ((n : ℝ) + 1) ^ 2 := by nlinarith only [hn, sq_nonneg (n : ℝ)]
  have hd : 0 < (1024 : ℝ) * ((n : ℝ) + 1) ^ 2 := zero_lt_one.trans_le hden
  have hβ : 0 < β := div_pos (pow_pos hη.1 3) hd
  have hsq : η ^ 2 ≤ 1 := by nlinarith only [hη.1, hη.2]
  have hcube : η ^ 3 ≤ η := by
    have hh := mul_le_mul_of_nonneg_left hsq hη.1.le
    nlinarith only [hh]
  have hβη : β ≤ η := by
    apply (div_le_iff₀ hd).mpr
    exact hcube.trans (le_mul_of_one_le_right hη.1.le hden)
  refine ⟨⟨hβ, hβη⟩, ?_, ?_⟩
  · have hβ1 := hβη.trans hη.2
    nlinarith only [hβ, hβη, hβ1]
  · dsimp only [β, splittingExtensionScaleFactor]
    exact mul_div_cancel₀ _ hd.ne'

/-- A positive analytic budget, chosen after the inner scale and radial scale. -/
def splittingExtensionAnalyticErrorTolerance (n : ℕ) (η β ℓ : ℝ) : ℝ :=
  min (η ^ 2 * β ^ 2 * ℓ ^ 4 / (1024 * ((n : ℝ) + 1)))
    ((η ^ 2 * β * ℓ ^ 2 / (1024 * ((n : ℝ) + 1))) ^ 2)

/-- Both the linear and square-root analytic errors have explicit small bounds. -/
theorem splittingExtensionAnalyticErrorTolerance_spec (n : ℕ) {η β ℓ : ℝ}
    (hη : 0 < η) (hβ : 0 < β) (hℓ : 0 < ℓ) :
    let σ := splittingExtensionAnalyticErrorTolerance n η β ℓ
    0 < σ ∧ σ ≤ η ^ 2 * β ^ 2 * ℓ ^ 4 / (1024 * ((n : ℝ) + 1)) ∧
      Real.sqrt σ ≤ η ^ 2 * β * ℓ ^ 2 / (1024 * ((n : ℝ) + 1)) := by
  have hp : 0 ≤ η ^ 2 * β * ℓ ^ 2 / (1024 * ((n : ℝ) + 1)) := by positivity
  refine ⟨?_, min_le_left _ _, ?_⟩
  · dsimp only [splittingExtensionAnalyticErrorTolerance]
    positivity
  · have hh : splittingExtensionAnalyticErrorTolerance n η β ℓ ≤
        (η ^ 2 * β * ℓ ^ 2 / (1024 * ((n : ℝ) + 1))) ^ 2 := min_le_right _ _
    have hs := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq hp] at hs
    exact hs

/-- The contracted splitting band lies inside the radial transport band with
its adjusted cutoff; its normalization time stays in the closed inner band. -/
theorem splittingExtension_innerBand_spec {U η β ℓ r ζ : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hβ : 0 < β) (hβsq : β ^ 2 ≤ η)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    let L := ℓ * r
    let ρ := β * L
    let ζ₀ := min ζ (η * β ^ 2)
    ζ₀ ∈ Ioo (0 : ℝ) 1 ∧
      Icc (splittingStart U η ρ) (splittingEnd U η ρ) ⊆
        Icc (U - L ^ 2) (U - ζ₀ * L ^ 2) ∧
      U - ρ ^ 2 ∈ Icc (splittingStart U η ρ) (splittingEnd U η ρ) ∧
      splittingEnd U η ρ - splittingStart U η ρ ≤ η⁻¹ * ρ ^ 2 := by
  let L := ℓ * r
  let ρ := β * L
  let ζ₀ := min ζ (η * β ^ 2)
  have hη1 : η ≤ 1 := hη.2.trans (by norm_num)
  have hζ₀ : ζ₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hζ.1 (mul_pos hη.1 (sq_pos_of_pos hβ)), (min_le_left _ _).trans_lt hζ.2⟩
  have hratio : η⁻¹ * β ^ 2 ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hη.1).mpr hβsq
  have hl : η⁻¹ * ρ ^ 2 ≤ L ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hratio (sq_nonneg L)
    dsimp only [ρ]
    nlinarith only [hh]
  have hd : ζ₀ * L ^ 2 ≤ η * ρ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right ζ (η * β ^ 2)) (sq_nonneg L)
    dsimp only [ρ, ζ₀]
    nlinarith only [hh]
  have hi : 1 ≤ η⁻¹ := by
    simpa only [inv_one] using inv_anti₀ hη.1 hη1
  refine ⟨hζ₀, Icc_subset_Icc (sub_le_sub_left hl U) (sub_le_sub_left hd U), ?_, ?_⟩
  · constructor
    · exact sub_le_sub_left (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hi (sq_nonneg ρ)) U
    · exact sub_le_sub_left (mul_le_of_le_one_left (sq_nonneg ρ) hη1) U
  · have hh := mul_nonneg hη.1.le (sq_nonneg ρ)
    dsimp only [splittingStart, splittingEnd]
    linarith only [hh]

end RicciFlow.Bamler.Structure
