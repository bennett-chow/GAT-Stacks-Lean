/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Local jet bounds for the first-order system of a centered gradient -/
noncomputable section
open Filter Set
open scoped Topology ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance : NormedAddCommGroup (E →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup (V →L[ℝ] E →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (V →L[ℝ] E →L[ℝ] V) := inferInstance

/-- A local linear first-order system bootstraps a zeroth-order bound to all jets.
The coefficients and forcing have their own actual coordinate jet bounds. -/
theorem centeredLimit_linear_system_jet_bounds
    {U : Set E} (hU : IsOpen U)
    (L : W →L[ℝ] V →L[ℝ] E →L[ℝ] V)
    (A : ℕ → E → W) (B : ℕ → E → E →L[ℝ] V) (J : ℕ → E → V)
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) U) (hB : ∀ n, ContDiffOn ℝ ∞ (B n) U)
    (hJ : ∀ n, ContDiffOn ℝ ∞ (J n) U)
    (heq : ∀ n x, x ∈ U → fderiv ℝ (J n) x = L (A n x) (J n x) + B n x)
    (hzero : ∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖J n x‖ ≤ C)
    (hcoeff : ∀ r : ℕ, ∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j ≤ r, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (A n) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ j (B n) x‖ ≤ C) :
    ∀ r : ℕ, ∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j ≤ r, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (J n) x‖ ≤ C := by
  intro r K hK hKU
  induction r with
  | zero =>
      obtain ⟨C, hC⟩ := hzero K hK hKU
      refine ⟨max 0 C, le_max_left _ _, hC.mono ?_⟩
      intro n hn j hj x hx
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simpa only [norm_iteratedFDeriv_zero] using (hn x hx).trans (le_max_right 0 C)
  | succ r ih =>
      obtain ⟨C, hC, hJC⟩ := ih
      obtain ⟨D, hD, hAD⟩ := hcoeff r K hK hKU
      let Z : ℝ := ‖L‖ * ∑ j ∈ Finset.range (r+1), (r.choose j : ℝ) * D * C + D
      refine ⟨max C Z, hC.trans (le_max_left _ _), ?_⟩
      filter_upwards [hJC, hAD] with n hn hcoeffn
      intro j hj x hx
      by_cases hjr : j ≤ r
      · exact (hn j hjr x hx).trans (le_max_left _ _)
      have hjs : j = r+1 := by omega
      subst j
      have hxU := hKU hx
      have hs := hU.mem_nhds hxU
      have hLA : ContDiffOn ℝ ∞ (fun z => L (A n z) (J n z)) U :=
        (L.contDiff.comp_contDiffOn (hA n)).clm_apply (hJ n)
      have hrec : fderiv ℝ (J n) =ᶠ[𝓝 x]
          (fun z => L (A n z) (J n z) + B n z) :=
        Filter.eventually_of_mem hs fun z hz => heq n z hz
      rw [← norm_iteratedFDeriv_fderiv, (hrec.iteratedFDeriv ℝ r).eq_of_nhds]
      have hadd := iteratedFDeriv_add_apply
        ((hLA.contDiffAt hs).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
        (((hB n).contDiffAt hs).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
      change ‖iteratedFDeriv ℝ r ((fun z => L (A n z) (J n z)) + B n) x‖ ≤ _
      rw [hadd]
      apply (norm_add_le _ _).trans
      apply (add_le_add ?_ (hcoeffn r le_rfl x hx).2).trans (le_max_right _ _)
      have hbil := L.norm_iteratedFDerivWithin_le_of_bilinear
        (hA n) (hJ n) hU.uniqueDiffOn hxU (by simp : (r : ℕ∞ω) ≤ ∞)
      simp_rw [iteratedFDerivWithin_of_isOpen _ hU hxU] at hbil
      apply hbil.trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hcoeffn k hkr x hx).1 (Nat.cast_nonneg _))
        (hn (r-k) (Nat.sub_le r k) x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hD)

end RicciFlow.VolumeDichotomy
