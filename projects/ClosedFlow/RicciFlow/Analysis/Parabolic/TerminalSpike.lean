/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TerminalSpike.Limits
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A smooth zero-initial scalar terminal-spike sequence

ER-MODEL-zero-initial-entropy: scalar PDE data only. No assertion about
canonical Ricci-flow kernel entropies or heat-kernel existence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TerminalSpike
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open Set Filter
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- The complete scalar terminal - spike diagnostic, with actual differential operators.
It gives no counterexample involving canonical Ricci - flow kernel entropy. -/
theorem exists_zero_initial_terminal_spike {e : V} (he : ‖e‖ = 1) {a : ℝ} (ha : 0 < a) :
    ∃ v : ℕ → ℝ → V → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × V => v j p.1 p.2) {p | -1 < p.1}) ∧
      (∀ j t, t ∈ Icc 0 1 → ∀ x, 0 ≤ v j t x) ∧
      (∀ j x, v j 0 x = 0) ∧
      (∀ j t, 0 < t → ∀ x,
        0 ≤ heatOperator (v j) t x ∧
        heatOperator (v j) t x ≤ (Module.finrank ℝ V : ℝ) / (2 * t) ∧
        2 / (Module.finrank ℝ V : ℝ) * t ^ 2 * (heatOperator (v j) t x) ^ 2 ≤
          heatOperator (fun s y => s ^ 2 * heatOperator (v j) s y) t x) ∧
      Tendsto (fun j => v j 1 0) atTop (𝓝 0) ∧
      (∀ j, v j 1 (a • e) = 1) ∧
      TendstoLocallyUniformlyOn (fun j => fun p : ℝ × V => v j p.1 p.2)
        (fun _ => 0) atTop {p | p.1 ∈ Ico 0 1} := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((normalization_tendsto he a).eventually_gt_atTop (Real.log 2))
  let L : ℕ → ℝ := fun j => (j : ℝ) + L₀
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_right atTop L₀ tendsto_natCast_atTop_atTop
  have hZ : ∀ j, Real.log 2 < normalization e a (L j) := by
    intro j
    exact hL₀ (L j) (by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) j])
  let v : ℕ → ℝ → V → ℝ := fun j => spike (normalization e a (L j)) (L j • e)
  refine ⟨v, fun j => spike_smooth _ _, fun j t ht x => spike_nonneg (hZ j) ht _ _,
    fun j x => spike_initial _ _ _, fun j t ht x => spike_nash_inequalities _ _ ht x,
    ?_, fun j => spike_terminal (hZ j), ?_⟩
  · have hi := (shiftedGaussian_origin_ratio_tendsto he ha).comp hL
    apply hi.congr'
    exact Eventually.of_forall (fun j => by
      change shiftedGaussian (L j • e) 1 0 / shiftedGaussian (L j • e) 1 (a • e) =
        spike (normalization e a (L j)) (L j • e) 1 0
      rw [shiftedGaussian_ratio_origin he, spike_origin_eq he (hZ j)])
  · intro U hU p hp
    obtain ⟨W, hW, hconv⟩ := spike_locallyUniform_interior he a U hU p hp
    exact ⟨W, hW, hL.eventually hconv⟩

end DifferentialGeometry.Analysis.Parabolic.TerminalSpike

namespace DifferentialGeometry.Analysis.Parabolic.TerminalSpike
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open Set Filter
open scoped Topology

/-- The source statement on every positive - dimensional Euclidean space, at a e₁. -/
theorem exists_euclidean_zero_initial_terminal_spike (n : ℕ) (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) :
    ∃ v : ℕ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => v j p.1 p.2)
        {p | -1 < p.1}) ∧
      (∀ j t, t ∈ Icc 0 1 → ∀ x, 0 ≤ v j t x) ∧
      (∀ j x, v j 0 x = 0) ∧
      (∀ j t, 0 < t → ∀ x,
        0 ≤ heatOperator (v j) t x ∧
        heatOperator (v j) t x ≤ (n : ℝ) / (2 * t) ∧
        2 / (n : ℝ) * t ^ 2 * (heatOperator (v j) t x) ^ 2 ≤
          heatOperator (fun s y => s ^ 2 * heatOperator (v j) s y) t x) ∧
      Tendsto (fun j => v j 1 0) atTop (𝓝 0) ∧
      (∀ j, v j 1 (a • EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1) = 1) ∧
      TendstoLocallyUniformlyOn (fun j => fun p : ℝ × EuclideanSpace ℝ (Fin n) => v j p.1 p.2)
        (fun _ => 0) atTop {p | p.1 ∈ Ico 0 1} := by
  let : NeZero n := ⟨hn.ne'⟩
  simpa using exists_zero_initial_terminal_spike
    (e := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) (by simp) ha

end DifferentialGeometry.Analysis.Parabolic.TerminalSpike
