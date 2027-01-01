/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The integrated step of the Lichnerowicz eigenvalue estimate

Source: `harmonic-functions/eigenvalues.html#lichnerowicz` (and `obata.html` for the
equality case) in the Differential Geometry Stacks Project.

Let `(M, g)` be a closed Riemannian manifold of dimension `n ≥ 2` with
`Ric ≥ (n - 1) k g`, and let `u` be an eigenfunction, `Δu = -λ u`, with `λ > 0`.
Write the four integrals over `M` as real numbers:

* `P = ∫ u²` (positive, since `u ≠ 0`);
* `G = ∫ |∇u|²`, and integration by parts gives `G = λ P`;
* `Hs = ∫ |∇²u|²`; the trace inequality `|∇²u|² ≥ (Δu)² / n = λ² u² / n`
  integrates to `Hs ≥ λ² P / n`;
* `Rc = ∫ Ric(∇u, ∇u)`; the curvature hypothesis gives `Rc ≥ (n - 1) k G`.

Integrating the Bochner formula `½ Δ|∇u|² = |∇²u|² + ⟨∇u, ∇Δu⟩ + Ric(∇u, ∇u)`
over the closed manifold, and using `∫⟨∇u, ∇Δu⟩ = -λ ∫ |∇u|² = -λ G`, gives
`0 = Hs - λ G + Rc`.

From these relations alone we conclude `λ ≥ n k` (`lichnerowicz_integrated`).
If `λ = n k`, both inequalities are equalities (`lichnerowicz_integrated_eq`):
`Hs = λ² P / n` and `Rc = (n - 1) k G`. The pointwise consequence
`∇²u = -(λ / n) u g` used in Obata's theorem needs the vanishing of the integral of a
continuous nonnegative function, and is a separate step not treated here.
-/

namespace RicciFlow.Analysis.Lichnerowicz

/-- **Lichnerowicz estimate, integrated form.** Let `n ≥ 2` be the dimension, `k` the
Ricci lower bound constant (`Ric ≥ (n - 1) k g`), and `lam > 0` the eigenvalue
(`Δu = -lam u`). The reals `P = ∫ u²`, `G = ∫ |∇u|²`, `Hs = ∫ |∇²u|²` and
`Rc = ∫ Ric(∇u, ∇u)` satisfy `P > 0`, `G = lam P` (integration by parts),
`Hs ≥ lam² P / n` (trace inequality), `Hs - lam G + Rc = 0` (integrated Bochner
formula) and `Rc ≥ (n - 1) k G` (Ricci bound). Then `lam ≥ n k`.

Proof: the Bochner identity and the Ricci bound give
`Hs = lam G - Rc ≤ lam² P - (n - 1) k lam P`; with the trace bound this yields
`0 ≤ lam P (n - 1) (lam - n k)`. Since `lam > 0`, `P > 0` and `n ≥ 2`, the
factor `lam P (n - 1)` is positive, so `lam ≥ n k`. The hypothesis `n ≥ 2` is
needed: for `n = 1` the trace inequality carries no information about curvature. -/
theorem lichnerowicz_integrated (n : ℕ) (hn : 2 ≤ n) (k lam P G Hs Rc : ℝ)
    (hlam : 0 < lam) (hP : 0 < P) (hG : G = lam * P)
    (hHs : lam ^ 2 * P / (n : ℝ) ≤ Hs) (hB : Hs - lam * G + Rc = 0)
    (hRc : ((n : ℝ) - 1) * k * G ≤ Rc) : (n : ℝ) * k ≤ lam := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  -- Clear the denominator in the trace bound: `lam² P ≤ n Hs`.
  have h1 : lam ^ 2 * P ≤ (n : ℝ) * Hs := by
    rw [div_le_iff₀ hnpos] at hHs
    linarith
  -- Bochner and the Ricci bound: `Hs ≤ lam² P - (n - 1) k lam P`.
  have h2 : Hs ≤ lam ^ 2 * P - ((n : ℝ) - 1) * k * (lam * P) := by
    subst hG
    nlinarith
  -- Combine: `0 ≤ (lam P (n - 1)) (lam - n k)`.
  have h3 : 0 ≤ (lam * P * ((n : ℝ) - 1)) * (lam - (n : ℝ) * k) := by
    have := mul_le_mul_of_nonneg_left h2 hnpos.le
    nlinarith
  have hpos : 0 < lam * P * ((n : ℝ) - 1) := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have := nonneg_of_mul_nonneg_right h3 hpos
  linarith

/-- **Equality case of the integrated Lichnerowicz estimate.** Under the relations of
`lichnerowicz_integrated` (dimension `n ≥ 2`, `G = lam P`, trace bound
`Hs ≥ lam² P / n`, integrated Bochner formula `Hs - lam G + Rc = 0`, Ricci bound
`Rc ≥ (n - 1) k G`), suppose the eigenvalue attains the bound, `lam = n k`. Then both
inequalities are equalities: `Hs = lam² P / n` and `Rc = (n - 1) k G`.

Proof: the two slacks `Hs - lam² P / n` and `Rc - (n - 1) k G` are nonnegative, and
by the Bochner identity their sum is
`lam G - lam² P / n - (n - 1) k lam P = lam² P (1 - 1/n - (n - 1)/n) = 0`,
using `G = lam P` and `k = lam / n`. Hence both vanish. Positivity of `lam` and `P`
is not needed here; `n ≥ 2` is used only to divide by `n`. -/
theorem lichnerowicz_integrated_eq (n : ℕ) (hn : 2 ≤ n) (k lam P G Hs Rc : ℝ)
    (hG : G = lam * P) (hHs : lam ^ 2 * P / (n : ℝ) ≤ Hs) (hB : Hs - lam * G + Rc = 0)
    (hRc : ((n : ℝ) - 1) * k * G ≤ Rc) (hk : lam = (n : ℝ) * k) :
    Hs = lam ^ 2 * P / (n : ℝ) ∧ Rc = ((n : ℝ) - 1) * k * G := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := by positivity
  -- The sum of the two slacks vanishes.
  have hsum : (Hs - lam ^ 2 * P / (n : ℝ)) + (Rc - ((n : ℝ) - 1) * k * G) = 0 := by
    have hHs' : Hs = lam * G - Rc := by linarith
    rw [hHs', hG, hk]
    field_simp
    ring
  constructor <;> linarith

end RicciFlow.Analysis.Lichnerowicz
