/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
/-! # Actual fast subsequences for intrinsic Cauchy families -/
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence Filter
open scoped ENNReal Topology
universe u
variable {A J : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)

/-- An intrinsic Cauchy family admits a strictly increasing subsequence and
actual binary comparisons at ANY prescribed positive radii. Correspondences,
exceptional sets and coupling measures are produced from the strict intrinsic
threshold characterization, rather than supplied by the caller. -/
theorem exists_subsequence_comparisons_of_cauchy
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      fDistance (P i) (P j) J ≤ ENNReal.ofReal ε)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ C : ∀ n, BinaryCorrespondence.{u, u} (P (φ n)) (P (φ (n + 1))),
        Nonempty (∀ n, (C n).AdmissibleComparison false true
          (P (φ n)).conjugate (P (φ (n + 1))).conjugate J (r n)) := by
  classical
  choose N hN using fun n => hc (r n / 2) (half_pos (hr n))
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun n m => max (N (n + 1)) (m + 1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change φ n < max (N (n + 1)) (φ n + 1)
    exact (Nat.lt_succ_self (φ n)).trans_le (le_max_right _ _)
  have hNφ (n : ℕ) : N n ≤ φ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hex (n : ℕ) : ∃ C : BinaryCorrespondence.{u, u} (P (φ n)) (P (φ (n + 1))),
      Nonempty (C.AdmissibleComparison false true
        (P (φ n)).conjugate (P (φ (n + 1))).conjugate J (r n)) := by
    have hd : fDistance (P (φ n)) (P (φ (n + 1))) J < ENNReal.ofReal (r n) :=
      (hN n (φ n) (hNφ n) (φ (n + 1))
        ((hNφ n).trans (hφ.monotone (Nat.le_succ n)))).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (hr n)).mpr (by linarith [hr n]))
    obtain ⟨C, a, ⟨B⟩, ha⟩ := (fDistance_lt_iff_comparison _ _ J).mp hd
    have har : a ≤ r n := ((ENNReal.ofReal_lt_ofReal_iff (hr n)).mp ha).le
    exact ⟨C, ⟨B.monoRadius har⟩⟩
  choose C hC using hex
  exact ⟨φ, hφ, C, ⟨fun n => Classical.choice (hC n)⟩⟩
end Bamler.MetricFlowPair
