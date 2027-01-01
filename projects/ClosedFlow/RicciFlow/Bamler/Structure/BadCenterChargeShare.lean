/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeAnnulus

/-! # The share of one stopping pole carried by a dyadic ball

Arithmetic of the own-pole charge in Bamler III, Proposition 17.3. The
saturated stopping cost `D ≥ σ(1-η)/(4 det A)` exceeds the pole-kernel charge
`I` by at most `2β`. With `2β` at most half the saturation, a dyadic
domination of `ρ^4 I` with a small exterior tail leaves one ball carrying
mass at least `ρ^4 σ(1-η)/(16 C det A)` times its normalized weight.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace RicciFlow.Bamler.Structure

/-- One dyadic ball carries the prescribed share of the saturated cost. -/
theorem exists_charged_dyadic_share
    {N : ℕ} (b w m : ℕ → ℝ) {σ η ρ dA D I β C U : ℝ}
    (hb : ∀ j ∈ range N, 0 ≤ b j) (hw : ∑ j ∈ range N, b j * w j ≤ 1)
    (hσ : 0 < σ) (hη : η < 1) (hρ : 0 < ρ) (hdA : 0 < dA) (hC : 0 < C)
    (hsat : σ * (1 - η) / (4 * dA) ≤ D) (hcost : D ≤ I + 2 * β)
    (hβ : 2 * β ≤ σ * (1 - η) / (8 * dA))
    (hdom : ρ ^ 4 * I ≤ C * (∑ j ∈ range N, b j * m j + b N * U))
    (htail : C * (b N * U) ≤ ρ ^ 4 * (σ * (1 - η) / (8 * dA)) / 2) :
    ∃ j ∈ range N, ρ ^ 4 * (σ * (1 - η) / (8 * dA)) / (2 * C) * w j ≤ m j := by
  have hc₀ : 0 < ρ ^ 4 * (σ * (1 - η) / (8 * dA)) := by
    have : 0 < 1 - η := by linarith only [hη]
    positivity
  apply exists_index_mass_ge_of_weighted_sum_add_tail b w m hb hw hc₀ hC _ htail
  have hI : σ * (1 - η) / (8 * dA) ≤ I := by
    have h4 : σ * (1 - η) / (4 * dA) = 2 * (σ * (1 - η) / (8 * dA)) := by
      field_simp; ring
    linarith only [hsat, hcost, hβ, h4]
  have hρ4 : 0 ≤ ρ ^ 4 := by positivity
  exact (mul_le_mul_of_nonneg_left hI hρ4).trans hdom

end RicciFlow.Bamler.Structure
