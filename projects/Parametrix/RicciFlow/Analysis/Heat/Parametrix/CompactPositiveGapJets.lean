/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-! # Weighted tensor bounds on compact sets separated from equal times -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a compact positive-gap core, every actual continuous jet admits a
uniform Gaussian-weighted bound. The core is required to avoid gap zero. -/
theorem exists_positive_gap_compact_jet_bound {U K : Set (E × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F S : E × ℝ → ℝ} {q : ℕ} (hF : ContDiffOn ℝ q F U) (hS : ContinuousOn S U)
    (htime : ∀ z ∈ U, 0 < z.2) (a : ℝ) :
    ∃ C > 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ q F x‖ ≤
      C * x.2 ^ a * Real.exp (-S x / (2 * x.2)) := by
  let W := fun x : E × ℝ => x.2 ^ (-a) * Real.exp (S x / (2 * x.2))
  have hW : ContinuousOn W U :=
    (continuousOn_snd.rpow_const (fun z hz => Or.inl (htime z hz).ne')).mul
      (Real.continuous_exp.comp_continuousOn
        (hS.div ((continuousOn_const (c := (2 : ℝ))).mul continuousOn_snd)
          (fun z hz => mul_ne_zero (by norm_num) (htime z hz).ne')))
  have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ q F x‖ * W x) U :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hF hU le_rfl).norm).mul hW
  obtain ⟨B, hb⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  have hh := htime x (hKU hx)
  have hw : 0 < x.2 ^ a * Real.exp (-S x / (2 * x.2)) :=
    mul_pos (Real.rpow_pos_of_pos hh a) (Real.exp_pos _)
  have hcancel : W x * (x.2 ^ a * Real.exp (-S x / (2 * x.2))) = 1 := by
    have he : Real.exp (S x / (2 * x.2)) * Real.exp (-S x / (2 * x.2)) = 1 := by
      rw [← Real.exp_add]
      have hz : S x / (2 * x.2) + -S x / (2 * x.2) = 0 := by ring
      rw [hz, Real.exp_zero]
    dsimp only [W]
    rw [Real.rpow_neg hh.le]
    calc
      _ = (x.2 ^ a)⁻¹ * x.2 ^ a *
          (Real.exp (S x / (2 * x.2)) * Real.exp (-S x / (2 * x.2))) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hh a).ne', he, one_mul]
  have hb0 : |‖iteratedFDeriv ℝ q F x‖ * W x| ≤ B := by
    simpa only [Real.norm_eq_abs] using hb x hx
  have hb' : ‖iteratedFDeriv ℝ q F x‖ * W x ≤ max B 1 :=
    (le_abs_self _).trans (hb0.trans (le_max_left _ _))
  have ht := mul_le_mul_of_nonneg_right hb' hw.le
  rw [mul_assoc, hcancel, mul_one] at ht
  simpa only [mul_assoc] using ht

end HeatParametrix
