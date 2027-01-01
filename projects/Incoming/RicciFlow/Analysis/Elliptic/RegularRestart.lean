/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.UniformGrid
import RicciFlow.Analysis.Elliptic.ImplicitSolution

/-! # Smoothing at a positive node

The two trajectories use the same mass operator at each step. We
only approximate the restarted input. Stability controls all outputs.
-/

open Set Filter

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  {N : ℕ} {τ : ℕ → ℝ} {u v : ℕ → X → ℝ}

/-- The operator may change from one step to the next. -/
def ShareImplicitSteps (μ : Measure X) (N : ℕ) (τ : ℕ → ℝ)
    (u v : ℕ → X → ℝ) : Prop :=
  ∀ j < N, Measurable (u j) ∧ Measurable (v j) ∧
    ∃ P m, IsLocalFixedMass P m ∧
      SolvesExponentialStep P m μ (τ (j + 1) - τ j) (u j) (u (j + 1)) ∧
      SolvesExponentialStep P m μ (τ (j + 1) - τ j) (v j) (v (j + 1))

variable [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

/-- Repeating the pointwise mass comparison loses no constants. -/
theorem ShareImplicitSteps.contract (data : ShareImplicitSteps μ N τ u v)
    (inc : ∀ j < N, τ j < τ (j + 1)) {δ : ℝ}
    (close : ∀ x, |u 0 x - v 0 x| ≤ δ) :
    ∀ j ≤ N, ∀ x, |u j x - v j x| ≤ δ := by
  intro j hj
  induction j with
  | zero => exact close
  | succ j ih =>
    obtain ⟨mu, mv, P, m, hm, su, sv⟩ := data j hj
    exact su.abs_sub_le sv hm (sub_pos.mpr (inc j hj)) mu mv
      (Eventually.of_forall (ih (Nat.le_of_succ_le hj)))

variable {n : ℕ} {b M l T ε : ℝ} {ℓ : X → ℝ} {F D : ℝ × X → ℝ} {K : Set X}

/-- Approximate a single input within any prescribed tolerance on
this fixed grid. The comparison trajectory solves the regular equations. -/
def HasRegularRestarts (μ : Measure X) (n : ℕ) (b M : ℝ) (F D : ℝ × X → ℝ) (ℓ : X → ℝ)
    (N : ℕ) (τ : ℕ → ℝ) (u : ℕ → X → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ v, ShareImplicitSteps μ N τ u v ∧
    (∀ x, |u 0 x - v 0 x| ≤ δ) ∧ Complex.IsRegularGrid n b M F D ℓ N τ v

/-- A mesh threshold independent of the smoothing. The comparison
error on the chosen compact set is at most the error at the positive
restart plus the prescribed tolerance. -/
theorem grid_error_of_regular_restarts (μ : Measure X) [μ.IsOpenPosMeasure]
    (smooth : Complex.HasRegularTimes b F D)
    (bounded : ∀ s ∈ Ioo 0 b, ∀ x, |F (s, x)| ≤ M)
    (pole : Continuous ℓ) (neg : ∀ x, ℓ x ≤ 0) (compact : ∀ r, IsCompact {x | r ≤ ℓ x})
    (hk : IsCompact K) (hl : 0 < l) (ht : T < b) (hb : 0 < b)
    (n : ℕ) (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ {N : ℕ} {τ : ℕ → ℝ} {u : ℕ → X → ℝ} {E : ℝ},
      HasRegularRestarts μ n b M F D ℓ N τ u → l ≤ τ 0 → τ N ≤ T →
      (∀ j < N, τ j < τ (j + 1) ∧ τ (j + 1) - τ j < h) →
      0 ≤ E → (∀ x, |u 0 x - F (τ 0, x)| ≤ E) →
      ∀ x ∈ K, |u N x - F (τ N, x)| ≤ E + ε := by
  obtain ⟨h, hh, cmp⟩ := smooth.grid_error bounded pole neg compact hk hl ht hb n he
  refine ⟨h, hh, ?_⟩
  intro N τ u E smoothable lo hi mesh e0 start x hx
  by_contra! bad
  let δ := (|u N x - F (τ N, x)| - (E + ε)) / 3
  have small : 0 < δ := by unfold δ; linarith
  obtain ⟨v, steps, init, regular⟩ := smoothable δ small
  have close := steps.contract (fun j hj => (mesh j hj).1) init N le_rfl x
  have base (y) : |v 0 y - F (τ 0, y)| ≤ E + δ := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (init y), abs_le.mp (start y)]
  have bound := cmp regular lo hi mesh (add_nonneg e0 small.le) base x hx
  have tri := abs_sub_le (u N x) (v N x) (F (τ N, x))
  unfold δ at close bound
  linarith

end MeasureTheory
