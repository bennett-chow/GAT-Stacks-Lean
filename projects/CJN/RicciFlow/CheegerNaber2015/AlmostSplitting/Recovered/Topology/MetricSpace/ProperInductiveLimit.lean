/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compact stages that capture increasing interior balls
have a proper canonical inductive limit. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Metric
variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
  {f : ∀ n, X n → X (n + 1)} (hf : ∀ n, Isometry (f n))

/-- Compatible stage basepoints give the same point of the canonical inductive limit. -/
theorem toInductiveLimit_basepoint
    (p : ∀ n, X n) (hp : ∀ n, f n (p n) = p (n + 1)) (n : ℕ) :
    toInductiveLimit hf n (p n) = toInductiveLimit hf 0 (p 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← hp n]
    exact (congrFun (toInductiveLimit_commute hf n) (p n)).trans ih

/-- Adjacent interior capture puts each global open ball in its corresponding stage. -/
theorem ball_subset_range_toInductiveLimit
    (p : ∀ n, X n) (hp : ∀ n, f n (p n) = p (n + 1))
    (R : ℕ → ℝ) (hR : Monotone R)
    (hcapture : ∀ n, ball (p (n + 1)) (R n) ⊆ range (f n)) (m : ℕ) :
    ball (toInductiveLimit hf 0 (p 0)) (R m) ⊆ range (toInductiveLimit hf m) := by
  have hrange : Monotone (fun n => range (toInductiveLimit hf n)) := by
    apply monotone_nat_of_le_succ
    intro n y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨f n x, congrFun (toInductiveLimit_commute hf n) x⟩
  have hpoint : ∀ n (x : X n), dist (toInductiveLimit hf n x)
      (toInductiveLimit hf 0 (p 0)) < R m →
        toInductiveLimit hf n x ∈ range (toInductiveLimit hf m) := by
    intro n
    induction n with
    | zero =>
      intro x _
      exact hrange (Nat.zero_le m) (mem_range_self x)
    | succ n ih =>
      intro x hx
      by_cases hnm : n + 1 ≤ m
      · exact hrange hnm (mem_range_self x)
      · have hmn : m ≤ n := by omega
        have hd : dist x (p (n + 1)) < R n := by
          rw [← (toInductiveLimit_isometry hf (n + 1)).dist_eq,
            toInductiveLimit_basepoint hf p hp]
          exact hx.trans_le (hR hmn)
        obtain ⟨y, rfl⟩ := hcapture n hd
        have heq := congrFun (toInductiveLimit_commute hf n) y
        change toInductiveLimit hf (n + 1) (f n y) = toInductiveLimit hf n y at heq
        rw [heq] at hx ⊢
        exact ih y hx
  rintro ⟨n, x⟩ hx
  exact hpoint n x hx

/-- Compact stages with cofinal ball capture make the canonical increasing union proper. -/
theorem properSpace_inductiveLimit_of_ball_capture
    [∀ n, CompactSpace (X n)] (p : ∀ n, X n)
    (hp : ∀ n, f n (p n) = p (n + 1))
    (R : ℕ → ℝ) (hR : Monotone R) (hRtop : Tendsto R atTop atTop)
    (hcapture : ∀ n, ball (p (n + 1)) (R n) ⊆ range (f n)) :
    ProperSpace (InductiveLimit hf) := by
  constructor
  intro x r
  obtain ⟨m, hm⟩ := (hRtop.eventually_gt_atTop
    (r + dist x (toInductiveLimit hf 0 (p 0)))).exists
  apply (isCompact_range (toInductiveLimit_isometry hf m).continuous).of_isClosed_subset
    isClosed_closedBall
  intro y hy
  apply ball_subset_range_toInductiveLimit hf p hp R hR hcapture m
  change dist y x ≤ r at hy
  apply (dist_triangle y x _).trans_lt
  linarith
end Metric
