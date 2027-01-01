import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive scalar sequence stays inside one produced buffer and tends to zero. -/
namespace Smoothability.DiracLocalGraph
open Filter Set
open scoped Topology
/-- One explicit sequence meets every support restriction associated with the chosen scale bound. -/
theorem exists_positive_scale_sequence (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n < ε₀) ∧ Tendsto ε atTop (𝓝[>] 0) := by
  let ε : ℕ → ℝ := fun n => ε₀ / ((n : ℝ) + 2)
  have hp (n : ℕ) : 0 < ε n ∧ ε n < ε₀ := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd : (0 : ℝ) < n + 2 := by positivity
    refine ⟨div_pos hε₀ hd, ?_⟩
    exact (div_lt_iff₀ hd).mpr (by nlinarith)
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat ε₀)
  exact ⟨ε, hp, tendsto_nhdsWithin_iff.mpr
    ⟨ht, Eventually.of_forall fun n => (hp n).1⟩⟩
end Smoothability.DiracLocalGraph
