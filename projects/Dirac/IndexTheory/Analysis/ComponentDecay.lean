import IndexTheory.Analysis.MultilinearComponentDerivatives
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Finite-order decay from scalar coordinate components -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- A common scalar-component decay estimate through a prescribed finite order
produces one operator-norm decay constant through exactly that order. The radius
threshold and decay rate are unchanged. -/
theorem exists_iteratedFDeriv_decay_of_scalar_components
    (b : Module.Basis ι ℝ E) (N : ℕ) (f : E → E →L[ℝ] E →L[ℝ] ℝ)
    {C τ R₀ : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ y : E, R₀ ≤ ‖y‖ → ContDiffAt ℝ N f y)
    (hdecay : ∀ k : ℕ, k ≤ N → ∀ y : E, R₀ ≤ ‖y‖ →
      ∀ s : Fin k → ι, ∀ i j : ι,
      |iteratedFDeriv ℝ k (fun z => f z (b i) (b j)) y (fun d => b (s d))| ≤
        C * ‖y‖ ^ (-τ - (k : ℝ))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, k ≤ N → ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k f y‖ ≤ D * ‖y‖ ^ (-τ - (k : ℝ)) := by
  classical
  choose A hA hbound using exists_norm_iteratedFDeriv_le_of_scalar_components b
  let D := (∑ k ∈ Finset.range (N + 1), A k) * C
  have hsum : 0 ≤ ∑ k ∈ Finset.range (N + 1), A k :=
    Finset.sum_nonneg fun k _ => (hA k).le
  refine ⟨D,mul_nonneg hsum hC,fun k hk y hy => ?_⟩
  have hr : 0 ≤ ‖y‖ ^ (-τ - (k : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have hAk : A k ≤ ∑ j ∈ Finset.range (N + 1), A j :=
    Finset.single_le_sum (fun j _ => (hA j).le) (Finset.mem_range.mpr (by omega))
  have h := hbound k f y ((hreg y hy).of_le (by exact_mod_cast hk))
    (C * ‖y‖ ^ (-τ - (k : ℝ))) (mul_nonneg hC hr) (hdecay k hk y hy)
  calc
    ‖iteratedFDeriv ℝ k f y‖ ≤ A k * (C * ‖y‖ ^ (-τ - (k : ℝ))) := h
    _ ≤ (∑ j ∈ Finset.range (N + 1), A j) * (C * ‖y‖ ^ (-τ - (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hAk (mul_nonneg hC hr)
    _ = D * ‖y‖ ^ (-τ - (k : ℝ)) := by dsimp [D]; ring

end IndexTheory
