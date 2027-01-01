/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Explicit numerical budgets for the normalized splitting extension -/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.Structure

/-- The explicit scale and error caps close all four numerical budgets.
The error parameter need not be nonnegative; its upper caps suffice. -/
theorem splittingExtension_analytic_budgets (n : ℕ) {η β ℓ σ : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1)
    (hβ : 0 < β) (hβcap : β ≤ η ^ 3 / (1024 * ((n : ℝ) + 1) ^ 2))
    (hσ : σ ≤ η ^ 2 * β ^ 2 * ℓ ^ 4 / (1024 * ((n : ℝ) + 1)))
    (hσroot : Real.sqrt σ ≤ η ^ 2 * β * ℓ ^ 2 / (1024 * ((n : ℝ) + 1))) :
    Real.sqrt σ / (Real.sqrt η * β * ℓ) ≤ η ∧
    σ / (β ^ 2 * ℓ ^ 3) ≤ η ∧
    σ / (β * ℓ ^ 2) + 3 * ((n : ℝ) + 1) * Real.sqrt σ / (β * ℓ) +
      2 * (n : ℝ) * β / η ≤ η ∧
    β / η + 2 * (σ / (2 * β ^ 2 * ℓ ^ 4) + 4 * (n : ℝ) * β ^ 2 / η ^ 2 +
      2 * σ / (η * ℓ ^ 2) + 6 * ((n : ℝ) + 1) * Real.sqrt σ / (η * ℓ)) +
      (Real.pi / (η * β)) * ((1 + 16 * (n : ℝ)) * σ / ℓ ^ 2 +
        (16 * (n : ℝ) + 32 * (n : ℝ) ^ 2) * β ^ 2 / (2 * η)) ≤ η := by
  let N := (n : ℝ) + 1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hN : 1 ≤ N := by dsimp only [N]; linarith
  have hNpos : 0 < N := by linarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hηpos := hη.1
  have hℓpos := hℓ.1
  have hℓ1 := hℓ.2
  have hη1 : η ≤ 1 := hη.2.trans (by norm_num)
  have hηsq : η ^ 2 ≤ η := by nlinarith
  have hℓsq : ℓ ^ 2 ≤ 1 := by nlinarith [hℓ.2]
  have hηsqrt : η ≤ Real.sqrt η := Real.le_sqrt_of_sq_le hηsq
  have hsqrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hηpos
  have hηcube : η ^ 3 ≤ η := by
    calc
      _ = η * η ^ 2 := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left (hηsq.trans hη1) hηpos.le
      _ = η := mul_one _
  have hβsmall : β ≤ η / 1024 := by
    calc
      β ≤ η ^ 3 / (1024 * N ^ 2) := hβcap
      _ ≤ η ^ 3 / 1024 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by nlinarith)
      _ ≤ η / 1024 := div_le_div_of_nonneg_right hηcube (by norm_num)
  have hβη : β ≤ η := hβsmall.trans (by linarith)
  have hβ1 : β ≤ 1 := hβη.trans hη1
  have hβsq : β ^ 2 ≤ 1 := by nlinarith
  have hB : N ^ 2 * β / η ^ 2 ≤ η / 1024 := by
    have hb := (le_div_iff₀ (show 0 < 1024 * N ^ 2 by positivity)).mp hβcap
    apply (div_le_iff₀ (sq_pos_of_pos hηpos)).mpr
    nlinarith only [hb]
  have hweight (q : ℝ) (hq : q ≤ N ^ 2) : q * β / η ^ 2 ≤ η / 1024 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hβ.le)
      (sq_nonneg η)).trans hB
  have hnN2 : (n : ℝ) ≤ N ^ 2 := by dsimp only [N]; nlinarith
  have hbη : β / η ≤ η / 1024 := by
    have hh := hweight η (hη1.trans hN2)
    have he : η * β / η ^ 2 = β / η := by field_simp
    rwa [he] at hh
  have hnβη : (n : ℝ) * β / η ≤ η / 1024 := by
    have hh := hweight ((n : ℝ) * η)
      ((mul_le_mul_of_nonneg_left hη1 hn).trans (by simpa only [mul_one] using hnN2))
    have he : ((n : ℝ) * η) * β / η ^ 2 = (n : ℝ) * β / η := by field_simp
    rwa [he] at hh
  have hnβsq : (n : ℝ) * β ^ 2 / η ^ 2 ≤ η / 1024 := by
    have hh := hweight ((n : ℝ) * β)
      ((mul_le_mul_of_nonneg_left hβ1 hn).trans (by simpa only [mul_one] using hnN2))
    convert hh using 1
    ring
  have hsmall (v : ℝ) (hv : v ≤ η) : v / (1024 * N) ≤ η / 1024 := by
    calc
      _ ≤ η / (1024 * N) := div_le_div_of_nonneg_right hv (by positivity)
      _ ≤ η / 1024 := div_le_div_of_nonneg_left hηpos.le (by norm_num) (by linarith)
  have hηℓ : η ^ 2 * ℓ ≤ η := by
    calc
      _ ≤ η * 1 := mul_le_mul hηsq hℓ.2 hℓpos.le hηpos.le
      _ = η := mul_one _
  have hηβℓ : η * β * ℓ ≤ η := by
    calc
      _ ≤ η * 1 * 1 := by gcongr
      _ = η := by ring
  have hηβsqℓsq : η * β ^ 2 * ℓ ^ 2 ≤ η := by
    calc
      _ ≤ η * 1 * 1 := by gcongr
      _ = η := by ring
  have hηsqβℓsq : η ^ 2 * β * ℓ ^ 2 ≤ η := by
    calc
      _ ≤ η * 1 * 1 := by gcongr
      _ = η := by ring
  have hrootOld : Real.sqrt σ / (Real.sqrt η * β * ℓ) ≤ η / 1024 := by
    calc
      _ ≤ (η ^ 2 * β * ℓ ^ 2 / (1024 * N)) / (Real.sqrt η * β * ℓ) :=
        div_le_div_of_nonneg_right hσroot (by positivity)
      _ = η ^ 2 * ℓ / (1024 * N * Real.sqrt η) := by field_simp
      _ ≤ η / 1024 := by
        apply (div_le_iff₀ (show 0 < 1024 * N * Real.sqrt η by positivity)).mpr
        calc
          η ^ 2 * ℓ = η * η * ℓ := by ring
          _ ≤ η * Real.sqrt η * N := by gcongr; exact hℓ.2.trans hN
          _ = _ := by ring
  have hσmixed : σ / (β ^ 2 * ℓ ^ 3) ≤ η / 1024 := by
    calc
      _ ≤ (η ^ 2 * β ^ 2 * ℓ ^ 4 / (1024 * N)) / (β ^ 2 * ℓ ^ 3) :=
        div_le_div_of_nonneg_right hσ (by positivity)
      _ = η ^ 2 * ℓ / (1024 * N) := by field_simp
      _ ≤ η / 1024 := hsmall _ hηℓ
  have hσheat : σ / (β * ℓ ^ 2) ≤ η / 1024 := by
    calc
      _ ≤ (η ^ 2 * β ^ 2 * ℓ ^ 4 / (1024 * N)) / (β * ℓ ^ 2) :=
        div_le_div_of_nonneg_right hσ (by positivity)
      _ = η ^ 2 * β * ℓ ^ 2 / (1024 * N) := by field_simp
      _ ≤ η / 1024 := hsmall _ hηsqβℓsq
  have hrootHeat : N * Real.sqrt σ / (β * ℓ) ≤ η / 1024 := by
    calc
      _ ≤ N * (η ^ 2 * β * ℓ ^ 2 / (1024 * N)) / (β * ℓ) := by gcongr
      _ = η ^ 2 * ℓ / 1024 := by field_simp
      _ ≤ η / 1024 := div_le_div_of_nonneg_right hηℓ (by norm_num)
  have hσenergy : σ / (2 * β ^ 2 * ℓ ^ 4) ≤ η / 1024 := by
    calc
      _ ≤ (η ^ 2 * β ^ 2 * ℓ ^ 4 / (1024 * N)) / (2 * β ^ 2 * ℓ ^ 4) :=
        div_le_div_of_nonneg_right hσ (by positivity)
      _ = (η ^ 2 / 2) / (1024 * N) := by field_simp
      _ ≤ η / 1024 := hsmall _ (by nlinarith)
  have hσmean : σ / (η * ℓ ^ 2) ≤ η / 1024 := by
    calc
      _ ≤ (η ^ 2 * β ^ 2 * ℓ ^ 4 / (1024 * N)) / (η * ℓ ^ 2) :=
        div_le_div_of_nonneg_right hσ (by positivity)
      _ = η * β ^ 2 * ℓ ^ 2 / (1024 * N) := by field_simp
      _ ≤ η / 1024 := hsmall _ hηβsqℓsq
  have hrootMean : N * Real.sqrt σ / (η * ℓ) ≤ η / 1024 := by
    calc
      _ ≤ N * (η ^ 2 * β * ℓ ^ 2 / (1024 * N)) / (η * ℓ) := by gcongr
      _ = η * β * ℓ / 1024 := by field_simp
      _ ≤ η / 1024 := div_le_div_of_nonneg_right hηβℓ (by norm_num)
  have hcoef : (1 + 16 * (n : ℝ)) / N ≤ 16 := by
    apply (div_le_iff₀ hNpos).mpr
    dsimp only [N]
    linarith
  have hpiσ : (Real.pi / (η * β)) * ((1 + 16 * (n : ℝ)) * σ / ℓ ^ 2) ≤
      64 * η / 1024 := by
    calc
      _ ≤ (Real.pi / (η * β)) * ((1 + 16 * (n : ℝ)) *
          (η ^ 2 * β ^ 2 * ℓ ^ 4 / (1024 * N)) / ℓ ^ 2) := by gcongr
      _ = Real.pi * ((1 + 16 * (n : ℝ)) / N) * η * β * ℓ ^ 2 / 1024 := by
        field_simp
      _ ≤ 4 * 16 * η * 1 * 1 / 1024 := by gcongr; exact Real.pi_le_four
      _ = _ := by ring
  have hpiβ : (Real.pi / (η * β)) *
      ((16 * (n : ℝ) + 32 * (n : ℝ) ^ 2) * β ^ 2 / (2 * η)) ≤ 64 * η / 1024 := by
    have hc : (16 * (n : ℝ) + 32 * (n : ℝ) ^ 2) / 2 ≤ 16 * N ^ 2 := by
      dsimp only [N]
      nlinarith
    calc
      _ = Real.pi * ((16 * (n : ℝ) + 32 * (n : ℝ) ^ 2) / 2) * β / η ^ 2 := by
        field_simp
      _ ≤ 4 * (16 * N ^ 2) * β / η ^ 2 := by gcongr; exact Real.pi_le_four
      _ = 64 * (N ^ 2 * β / η ^ 2) := by ring
      _ ≤ 64 * (η / 1024) := mul_le_mul_of_nonneg_left hB (by norm_num)
      _ = _ := by ring
  refine ⟨hrootOld.trans (by linarith), hσmixed.trans (by linarith), ?_, ?_⟩
  · calc
      _ = σ / (β * ℓ ^ 2) + 3 * (N * Real.sqrt σ / (β * ℓ)) +
          2 * ((n : ℝ) * β / η) := by dsimp only [N]; ring
      _ ≤ η / 1024 + 3 * (η / 1024) + 2 * (η / 1024) := by gcongr
      _ ≤ η := by linarith
  · calc
      _ = β / η + 2 * (σ / (2 * β ^ 2 * ℓ ^ 4) +
          4 * ((n : ℝ) * β ^ 2 / η ^ 2) + 2 * (σ / (η * ℓ ^ 2)) +
          6 * (N * Real.sqrt σ / (η * ℓ))) +
          (Real.pi / (η * β)) * ((1 + 16 * (n : ℝ)) * σ / ℓ ^ 2) +
          (Real.pi / (η * β)) *
            ((16 * (n : ℝ) + 32 * (n : ℝ) ^ 2) * β ^ 2 / (2 * η)) := by
        dsimp only [N]
        ring
      _ ≤ η / 1024 + 2 * (η / 1024 + 4 * (η / 1024) + 2 * (η / 1024) +
          6 * (η / 1024)) + 64 * η / 1024 + 64 * η / 1024 := by gcongr
      _ ≤ η := by linarith

end RicciFlow.Bamler.Structure
