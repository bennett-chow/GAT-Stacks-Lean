/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing horizontal estimate.
-/
import RicciFlow.Analysis.Elliptic.FlatTrace
import RicciFlow.Analysis.Elliptic.PoleContact
import RicciFlow.Analysis.Elliptic.CircleConverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Outgoing horizontal estimate on a fixed positive mesh

The analytic inputs are explicit. The trace and the pole live on the common
regular open, never on the singular target. No positive lower bound for the
trace near the deleted set or uniform bound on the pole cost is specified.
-/

noncomputable section

open Filter Metric
open scoped ContDiff BigOperators

namespace MMPCheck

/-- At one node, S is the trace of the pulled back projective form and B is
the old metric contracted with that form using two new inverses. The real
Laplacian acts only on the two smooth functions and their penalized sums. -/
def HorizontalNode {X : Type*} [TopologicalSpace X]
    (C h : ℝ) (S B : X → ℝ) : Prop :=
  Continuous S ∧ (∀ x, 0 < S x) ∧ BddAbove (Set.range S) ∧
  ∃ (ψ : X → ℝ) (Δ : (X → ℝ) → X → ℝ) (K : ℝ),
    Continuous ψ ∧ (∀ x, ψ x ≤ 0) ∧ Tendsto ψ (cocompact X) atBot ∧
    (∀ x, -K ≤ Δ ψ x) ∧
    (∀ x, (B x / S x - 1) / h - C * S x ≤ Δ (Real.log ∘ S) x) ∧
    ∀ δ : ℝ, 0 < δ →
      let F := fun x => Real.log (S x) + δ * ψ x
      (∀ x, Δ F x = Δ (Real.log ∘ S) x + δ * Δ ψ x) ∧
      ∀ y, (∀ x, F x ≤ F y) → Δ F y ≤ 0

/-- The first node uses the given lower bound by a times the marked form.
At each subsequent node the old metric is diagonal in a new unitary frame.
The diagonal entries s of the marked form may vanish individually. -/
def HorizontalNodes {X : Type*} [TopologicalSpace X] (n N : ℕ) (a C h : ℝ)
    (S B : ℕ → X → ℝ) : Prop :=
  (∀ k, 0 < k → k ≤ N → HorizontalNode C h (S k) (B k)) ∧
  (∀ x, ∃ s : Fin n → ℝ, (∑ i, s i) = S 1 x ∧ a * ∑ i, (s i)^2 ≤ B 1 x) ∧
  ∀ k, 0 < k → k < N → ∀ x, ∃ d s : Fin n → ℝ,
    (∀ i, 0 < d i) ∧ (∀ i, 0 ≤ s i) ∧
    (∑ i, s i) = S (k+1) x ∧ (∑ i, d i * s i) = B (k+1) x ∧
    (∑ i, s i / d i) = S k x

/-- The dimension loss occurs once. The last clause reads out the bound
on each tangent direction from the elementary trace inequality. -/
def HorizontalRecurrence (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (n N : ℕ) (a C h : ℝ) (S B : ℕ → X → ℝ),
    0 < n → 0 < N → 0 < a → 0 ≤ C → 0 < h → C * (N * h) < a / n →
    HorizontalNodes n N a C h S B →
    (∀ k, 0 < k → k ≤ N → ∀ x, (a / n - C * (k * h)) * S k x ≤ 1) ∧
    ∀ x (σ G : ℝ), 0 ≤ G → σ ≤ S N x * G → (a / n - C * (N * h)) * σ ≤ G

/-- Smooth potentials on a test line, smoothly extended off a smaller chart.
Only their values have to converge. σ and G are in the same coordinates
as the Levi test. The conclusion keeps the full constant at fixed time. -/
def HorizontalLimit (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (n : ℕ) (a C t : ℝ), 0 < n → 0 < a → 0 ≤ C → 0 < t → C * t < a / n →
  ∀ (r : ℝ) (x : ℂ → X) (σ : ℂ → ℝ) (g : ℝ)
    (u : ℕ → ℂ → ℝ) (f : ℂ → ℝ), 0 < r →
    ContDiff ℝ ∞ f → Complex.diskLevi f 0 = g - (a / n - C * t) * σ 0 →
    TendstoUniformlyOn u f atTop (closedBall 0 r) →
    (∀ᶠ N in atTop, ContDiff ℝ ∞ (u N) ∧
      ∃ (S B : ℕ → X → ℝ) (G : ℂ → ℝ),
        HorizontalNodes n N a C (t / N) S B ∧
        ∀ z : ℂ, ‖z‖ < r → 0 ≤ G z ∧ σ z ≤ S N (x z) * G z ∧
          Complex.diskLevi (u N) z = G z - (a / n - C * t) * σ z) →
    (a / n - C * t) * σ 0 ≤ g

end MMPCheck
