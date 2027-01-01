/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.ParabolicNeighborhoodNashLower

/-! # Joint continuity of the original-anchor Nash lower budgets -/

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal Topology
namespace RicciFlow.Bamler.Entropy

/-- The actual transport budget varies jointly and continuously with its inputs. -/
theorem continuous_nashTransportLowerBudget
    {X : Type*} [TopologicalSpace X] (n : ℕ) (R Y : X → ℝ) (D L : X → ℝ≥0)
    (hR : Continuous R) (hY : Continuous Y) (hD : Continuous D) (hL : Continuous L) :
    Continuous (fun x => nashTransportLowerBudget n (R x) (Y x) (D x) (L x)) := by
  unfold nashTransportLowerBudget
  exact (hY.add (((continuous_const.sub hR).sqrt).mul
    (NNReal.continuous_coe.comp hD))).add
      (continuous_const.mul ((continuous_const.add
        (NNReal.continuous_coe.comp hL)).log (fun x =>
          ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (L x).coe_nonneg))))

/-- Continuity of the original-anchor budget includes zero spatial and time extents. -/
theorem continuous_parabolicNeighborhoodNashLowerBudget
    {X : Type*} [TopologicalSpace X] (n : ℕ) (Y τ₀ η : X → ℝ)
    (A Tm Tp : X → ℝ≥0) (hY : Continuous Y) (hτ₀ : Continuous τ₀)
    (hη : Continuous η) (hA : Continuous A) (hTm : Continuous Tm) (hTp : Continuous Tp)
    (hτ₀pos : ∀ x, 0 < τ₀ x) (hηpos : ∀ x, 0 < η x) :
    Continuous (fun x =>
      parabolicNeighborhoodNashLowerBudget n (Y x) (τ₀ x) (A x) (Tm x) (Tp x) (η x)) := by
  let gap : X → ℝ := fun x => η x ^ 2 / 2
  let t : X → ℝ := fun x => (Tm x : ℝ) + gap x
  let Φ : X → ℝ := fun x => max 1 (t x / τ₀ x) * (1 + 2 * t x / η x ^ 2)
  have hgap : Continuous gap := (hη.pow 2).div_const 2
  have ht : Continuous t := (NNReal.continuous_coe.comp hTm).add hgap
  have hgap_pos (x : X) : 0 < gap x := half_pos (sq_pos_of_pos (hηpos x))
  have ht_pos (x : X) : 0 < t x :=
    add_pos_of_nonneg_of_pos (Tm x).coe_nonneg (hgap_pos x)
  have hΦ : Continuous Φ :=
    (continuous_const.max (ht.div hτ₀ (fun x => (hτ₀pos x).ne'))).mul
      (continuous_const.add ((continuous_const.mul ht).div (hη.pow 2)
        (fun x => pow_ne_zero _ (hηpos x).ne')))
  have hΦ_pos (x : X) : 0 < Φ x := by
    apply mul_pos
    · exact zero_lt_one.trans_le (le_max_left _ _)
    · exact add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (mul_nonneg (by norm_num) (ht_pos x).le) (sq_nonneg _))
  have hY' : Continuous (fun x => Y x + (n : ℝ) / 2 * Real.log (Φ x)) :=
    hY.add (continuous_const.mul (hΦ.log (fun x => (hΦ_pos x).ne')))
  have hD : Continuous (fun x => Real.toNNReal ((A x : ℝ) / Real.sqrt (gap x))) :=
    continuous_real_toNNReal.comp ((NNReal.continuous_coe.comp hA).div hgap.sqrt
      (fun x => (Real.sqrt_pos.mpr (hgap_pos x)).ne'))
  have hL : Continuous (fun x => Real.toNNReal (((Tm x : ℝ) + Tp x) / gap x)) :=
    continuous_real_toNNReal.comp (((NNReal.continuous_coe.comp hTm).add
      (NNReal.continuous_coe.comp hTp)).div hgap (fun x => (hgap_pos x).ne'))
  simpa only [parabolicNeighborhoodNashLowerBudget, gap, t, Φ] using
    continuous_nashTransportLowerBudget n (fun _ : X => -(n : ℝ) / 2)
      (fun x => Y x + (n : ℝ) / 2 * Real.log (Φ x))
      (fun x => Real.toNNReal ((A x : ℝ) / Real.sqrt (gap x)))
      (fun x => Real.toNNReal (((Tm x : ℝ) + Tp x) / gap x))
      continuous_const hY' hD hL

end RicciFlow.Bamler.Entropy
