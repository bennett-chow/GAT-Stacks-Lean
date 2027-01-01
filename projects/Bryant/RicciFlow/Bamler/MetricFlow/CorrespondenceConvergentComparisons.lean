/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Actual comparisons along a convergent subsequence -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}

/-- Within-convergence produces a strictly increasing subsequence and ACTUAL
comparisons at any prescribed positive radii, retaining J and all original
coupling and exceptional-set requirements. -/
theorem exists_subsequence_comparisons_of_tendsto
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι)
    (hd : Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) J) atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ Nonempty (∀ n,
      C.AdmissibleComparison (φ (κ n)) j (μ (φ (κ n))) (μ j) J (r n)) := by
  classical
  choose N hN using fun n => eventually_atTop.mp
    (hd.eventually_lt_const (ENNReal.ofReal_pos.mpr (hr n)))
  let κ : ℕ → ℕ := Nat.rec (N 0) (fun n m => max (N (n + 1)) (m + 1))
  have hκ : StrictMono κ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change κ n < max (N (n + 1)) (κ n + 1)
    exact (Nat.lt_succ_self (κ n)).trans_le (le_max_right _ _)
  have hNκ (n : ℕ) : N n ≤ κ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hex (n : ℕ) : Nonempty
      (C.AdmissibleComparison (φ (κ n)) j (μ (φ (κ n))) (μ j) J (r n)) := by
    obtain ⟨a, ⟨B⟩, ha⟩ := fDistanceWithin_lt_iff.mp (hN n (κ n) (hNκ n))
    exact ⟨B.monoRadius (((ENNReal.ofReal_lt_ofReal_iff (hr n)).mp ha).le)⟩
  exact ⟨κ, hκ, ⟨fun n => Classical.choice (hex n)⟩⟩
end Bamler.MetricFlow.Correspondence
