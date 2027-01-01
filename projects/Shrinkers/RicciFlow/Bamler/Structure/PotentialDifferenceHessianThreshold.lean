/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceHessianParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceRicciCutoffs
import RicciFlow.Bamler.Structure.TwoPoleAlmostStaticParameters

/-! # A uniform threshold for the complete potential-difference Hessian error -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- After the small-gap and almost-static cutoffs are chosen from numerical
data, one positive threshold also makes the tensor-defect contribution
at most half the requested error. No flow enters this choice. -/
theorem exists_potentialDifferenceHessian_threshold (n : ℕ) (Y D L : ℝ)
    {β θ ζ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hζ : 0 < ζ) :
    let B := ((n : ℝ) / (2 * θ) + 1) / 2
    let κ := potentialDifferenceRicciGapCutoff β B ζ
    let e := potentialDifferenceStaticTolerance θ L β ζ
    ∃ δ₀ > 0,
      δ₀ ≤ min (potentialDifferenceTransferThreshold n Y D β θ L)
        (min e (twoPoleAlmostStaticThreshold n Y D κ e)) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, potentialDifferenceHessianError n Y D β θ L δ ≤ ζ / 2 := by
  dsimp only
  let B := ((n : ℝ) / (2 * θ) + 1) / 2
  let κ := potentialDifferenceRicciGapCutoff β B ζ
  let e := potentialDifferenceStaticTolerance θ L β ζ
  let cap := min (potentialDifferenceTransferThreshold n Y D β θ L)
    (min e (twoPoleAlmostStaticThreshold n Y D κ e))
  have hκ := (potentialDifferenceRicciGapCutoff_spec hβ hζ B).1
  have he := (potentialDifferenceStaticTolerance_spec hθ hζ L β).1.1
  have hcap : 0 < cap := lt_min (potentialDifferenceTransferThreshold_pos n Y D L hβ hθ)
    (lt_min he (twoPoleAlmostStaticThreshold_pos n Y D hκ he))
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), potentialDifferenceHessianError n Y D β θ L δ < ζ / 2 :=
    (tendsto_potentialDifferenceHessianError_zero n Y D β θ L).eventually
      (gt_mem_nhds (half_pos hζ))
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- The full Hessian threshold is selected before any geometric data. -/
def potentialDifferenceHessianThreshold (n : ℕ) (Y D β θ L ζ : ℝ) : ℝ :=
  if h : 0 < β ∧ 0 < θ ∧ 0 < ζ then
    Classical.choose (exists_potentialDifferenceHessian_threshold n Y D L h.1 h.2.1 h.2.2)
  else 0

theorem potentialDifferenceHessianThreshold_spec (n : ℕ) (Y D L : ℝ)
    {β θ ζ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hζ : 0 < ζ) :
    let B := ((n : ℝ) / (2 * θ) + 1) / 2
    let κ := potentialDifferenceRicciGapCutoff β B ζ
    let e := potentialDifferenceStaticTolerance θ L β ζ
    0 < potentialDifferenceHessianThreshold n Y D β θ L ζ ∧
      potentialDifferenceHessianThreshold n Y D β θ L ζ ≤
        min (potentialDifferenceTransferThreshold n Y D β θ L)
          (min e (twoPoleAlmostStaticThreshold n Y D κ e)) ∧
      ∀ δ ∈ Ioc (0 : ℝ) (potentialDifferenceHessianThreshold n Y D β θ L ζ),
        potentialDifferenceHessianError n Y D β θ L δ ≤ ζ / 2 := by
  have hh : 0 < β ∧ 0 < θ ∧ 0 < ζ := ⟨hβ, hθ, hζ⟩
  simpa only [potentialDifferenceHessianThreshold, dite_eq_left hh] using
    Classical.choose_spec (exists_potentialDifferenceHessian_threshold n Y D L hβ hθ hζ)

end RicciFlow.Bamler.Structure
