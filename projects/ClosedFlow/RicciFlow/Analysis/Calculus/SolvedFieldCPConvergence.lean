/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic

/-! # `C^∞` convergence to `0` of fields solving a coercive linear system (statement)

`SolvedFieldCPConvergenceStatement` is a generic statement, not proved here. On an open set
`O ⊆ ℝ × V` let `g_k(q, u, v)` be bilinear and `b_k(q, u)` linear in the fibre variables, with
`g_k → g_∞` and `b_k → 0` in `C^∞` on compacta of `{(q, u, v) : q ∈ O}`, `g_k` and `b_k`
eventually smooth there, `g_∞` smooth and positive definite on `O`. If eventually
`g_k(q, X_k(q), u) = -b_k(q, u)` for all `u` at every `q ∈ O` where `g_k(q)` is positive
definite, then on every compact `L ⊆ O` the fields `X_k` are eventually smooth on an open
`W ⊇ L` on which `g_k` is positive definite, and `X_k → 0` in `C^p` on `L` for every `p`.

*Why it is true.* Write `G_k(q) ∈ Bil(V)` and `β_k(q) ∈ V^*` for the coefficient maps. By
compactness of `L` and of the unit sphere, `g_∞ ≥ 2c|v|²` on `L`, so by the `C⁰` convergence
`G_k ≥ c|v|²` on `L` for large `k` and, by continuity of `G_k`, `G_k(q)` is invertible on an
open `W_k ⊇ L` inside `O`. There `X_k = -G_k^{-1} β_k` (the flat map of the bilinear form),
which is smooth. The `q`-derivatives of `G_k` and `β_k` at `q ∈ L` are bounded by the full
derivatives of `g_k`, `b_k` on `L × B̄₁ × B̄₁` and `L × B̄₁`, so `G_k` is bounded in `C^p` on `L`
(as `g_∞` is smooth) and `β_k → 0` in `C^p` on `L`; the derivatives of `G_k^{-1}` are
polynomials in those of `G_k` and in `G_k^{-1}` (bounded by `1/c`), so by Leibniz
`‖D^r X_k‖ ≤ C_r ∑_{j ≤ r} ‖D^j β_k‖ → 0` on `L`.
-/

set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.CheegerGromovCompactness

namespace RicciFlow.Analysis.Calculus

universe uV

/-- **`C^∞` convergence to `0` of fields solving a coercive linear system** (generic; see the
module docstring). -/
def SolvedFieldCPConvergenceStatement : Prop :=
  ∀ (V : Type uV) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (O : Set (ℝ × V)) (g : ℕ → ℝ × V × V × V → ℝ) (gInf : ℝ × V × V × V → ℝ)
    (b : ℕ → ℝ × V × V → ℝ) (X : ℕ → ℝ × V → V), IsOpen O →
    (∀ k (q : ℝ × V), ∃ A : V →L[ℝ] V →L[ℝ] ℝ, ∀ u v, g k (q.1, q.2, u, v) = A u v) →
    (∀ k (q : ℝ × V), ∃ ℓ : V →L[ℝ] ℝ, ∀ u, b k (q.1, q.2, u) = ℓ u) →
    MapCInfConvergenceOnCompacts {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} g gInf →
    MapCInfConvergenceOnCompacts {x : ℝ × V × V | (x.1, x.2.1) ∈ O} b (fun _ => 0) →
    ContDiffOn ℝ ∞ gInf {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} →
    (∀ q ∈ O, ∀ v : V, v ≠ 0 → 0 < gInf (q.1, q.2, v, v)) →
    (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (g k) {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} ∧
      ContDiffOn ℝ ∞ (b k) {x : ℝ × V × V | (x.1, x.2.1) ∈ O} ∧
      ∀ q ∈ O, (∀ v : V, v ≠ 0 → 0 < g k (q.1, q.2, v, v)) →
        ∀ u, g k (q.1, q.2, X k q, u) = -b k (q.1, q.2, u)) →
    ∀ L ⊆ O, IsCompact L → ∀ (p : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop,
      ∃ W : Set (ℝ × V), IsOpen W ∧ L ⊆ W ∧ ContDiffOn ℝ ∞ (X k) W ∧
        (∀ q ∈ W, ∀ v : V, v ≠ 0 → 0 < g k (q.1, q.2, v, v)) ∧
        ∀ q ∈ L, ∀ r : ℕ, r ≤ p → ‖iteratedFDeriv ℝ r (X k) q‖ ≤ ε

end RicciFlow.Analysis.Calculus
