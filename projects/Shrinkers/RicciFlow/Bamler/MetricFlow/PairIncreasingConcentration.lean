/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry
import RicciFlow.Bamler.MetricFlow.PairIncreasingCauchy
import RicciFlow.Bamler.MetricFlow.PairConcentrationStability
/-! # Actual concentrated limits on a conull union of retained sets -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u v
/-- Convergence in one correspondence retaining every increasing stage
preserves H-concentration on the ACTUAL limit if the stages cover its actual domain. -/
theorem isHConcentrated_of_convergesWithin_increasing
    {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    {J : ℕ → Set ℝ} (hJ : Monotone J)
    (h : ∀ k, ConvergesWithin P C (J k))
    (hcover : (P none).times ⊆ ⋃ k, J k) {H : NNReal}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H) :
    (P none).flow.IsHConcentrated H := by
  intro s t hst x y
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover s.2)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover t.2)
  exact (h (max i j)).kernel_variance_le hH s t
    (hJ (le_max_left i j) hi) (hJ (le_max_right i j) hj) hst x y
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
universe u
/-- A concentrated intrinsic Cauchy family for increasing retained sets of
conull union constructs ONE actual concentrated limit with time domain EXACTLY
that union, and ONE correspondence realizing all retained-stage convergences. -/
theorem exists_concentrated_limit_of_increasing_cauchy_conull
    {A : Set ℝ} (P : ℕ → MetricFlowPair.{u} A) (J : ℕ → Set ℝ) (hJ : Monotone J)
    (hnull : volume (A \ ⋃ k, J k) = 0)
    (hc : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      fDistance (P i) (P j) (J k) ≤ ENNReal.ofReal ε)
    {H : NNReal} (hH : ∀ n, (P n).flow.IsHConcentrated H) :
    ∃ Q : MetricFlowPair.{u} A, Q.times = ⋃ k, J k ∧ Q.flow.IsHConcentrated H ∧
      ∃ C : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P Q o).flow) A,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        (∀ n, C.times (some n) = (P n).times) ∧ C.times none = Q.times ∧
        ∀ k, ConvergesWithin (sequenceFamily P Q) C (J k) := by
  obtain ⟨Q, hQ, hlim⟩ := exists_limit_of_increasing_cauchy P J hJ hc
  let R := Q.conullRestrict hQ hnull
  let e := Q.conullRestrictIsometry hQ hnull
  have hRlim (k : ℕ) : Tendsto (fun n => fDistance (P n) R (J k)) atTop (𝓝 0) := by
    have he (n : ℕ) : fDistance (P n) Q (J k) = fDistance (P n) R (J k) :=
      e.fDistance_eq_right (subset_iUnion J k) (P n)
    simpa only [he] using hlim k
  obtain ⟨C, hcomp, hsep, ht, hnone, hconv⟩ := exists_convergesWithin_increasing P R J hJ hRlim
  let := hsep
  refine ⟨R, rfl, ?_, C, hcomp, hsep, ht, hnone, hconv⟩
  exact isHConcentrated_of_convergesWithin_increasing hJ hconv subset_rfl hH
end Bamler.MetricFlowPair
