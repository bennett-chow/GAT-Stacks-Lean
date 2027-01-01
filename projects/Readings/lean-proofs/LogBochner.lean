/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.LinearAlgebra.TraceInequalities

/-! # The Bochner inequality for the logarithm of a positive harmonic function

Let `u > 0` be harmonic on a Riemannian manifold `(Mⁿ, g)` with nonnegative Ricci curvature, put
`f = log u` and let `F = |∇f|²` be the squared gradient of `f`. Because `Δu = 0`, the function `f`
satisfies `Δf = -|∇f|² = -F`. The Bochner formula
`½ Δ|∇f|² = |∇²f|² + ⟨∇f, ∇Δf⟩ + Ric(∇f, ∇f)`, together with `∇Δf = -∇F`,
`|∇²f|² ≥ (Δf)² / n = F² / n` and `Ric ≥ 0`, gives the differential inequality

`ΔF + 2 ⟨∇f, ∇F⟩ ≥ (2 / n) F²`,

which drives the Cheng–Yau gradient estimate (DG Stacks,
`harmonic-functions/bochner.html#inequality` and `harmonic-functions/yau.html#relative`).

**Pointwise model.** At one point, in an orthonormal frame, the data are
* the Hessian `H = (Hᵢⱼ) = (∇ᵢ∇ⱼ f)`, a real `n × n` matrix, with squared norm `|H|² = Σᵢⱼ Hᵢⱼ²`
  and trace `tr H = Δf`;
* the gradient `v = ∇f ∈ ℝⁿ`, so `F = v ⬝ v`, and the gradient of `F` is `∇F = 2 H v`;
* the real number `ΔF` (`lapF`), the vector `∇Δf` (`gradLapf`) and the Ricci term
  `R = Ric(∇f, ∇f)`.

The hypotheses are the harmonic condition `tr H = -F`, the Bochner identity, the identity
`∇Δf = -∇F` and `R ≥ 0`. The trace bound `(tr H)² ≤ n |H|²` of
`RicciFlow.LinearAlgebra.TraceInequalities.trace_sq_le_card_mul_sum_sq` turns `|H|²` into `F² / n`.

The decisive calculation: by the Bochner identity and `∇Δf = -2Hv`,
`ΔF + 2 ⟨v, 2Hv⟩ = 2 |H|² + 2R ≥ 2 |H|² ≥ (2/n) (tr H)² = (2/n) F²`.
Symmetry of `H` and `n ≥ 1` hold in the geometric application but are not needed: the trace bound
holds for every square matrix, and for `n = 0` Lean reads `2 / 0` as `0`.
-/

open Matrix

namespace RicciFlow.Analysis.LogBochner

/-- **Bochner inequality for `log u`, pointwise form.** Let `H` be the Hessian of `f = log u` in an
orthonormal frame, `v = ∇f`, `F = v ⬝ v = |∇f|²`, so that `∇F = 2 H v`. Assume
* `tr H = -F` (`htr`: `u = e^f` is harmonic, so `Δf = -|∇f|²`);
* `ΔF / 2 = |H|² + ⟨v, ∇Δf⟩ + R` (`hBochner`, the Bochner formula, `|H|² = Σᵢⱼ Hᵢⱼ²`);
* `∇Δf = -∇F = -2 H v` (`hgrad`, the gradient of `htr`);
* `R = Ric(∇f, ∇f) ≥ 0` (`hR`).

Then `ΔF + 2 ⟨v, ∇F⟩ ≥ (2/n) F²`. The hypothesis `hgrad` cancels the cross term `⟨v, ∇Δf⟩`,
`hR` drops the curvature term, and the trace bound `(tr H)² ≤ n |H|²` with `htr` gives
`2 |H|² ≥ (2/n) F²`. -/
theorem log_harmonic_bochner_inequality {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (v gradLapf : Fin n → ℝ) (lapF R : ℝ)
    (htr : H.trace = -(v ⬝ᵥ v))
    (hBochner : lapF / 2 = ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2 + v ⬝ᵥ gradLapf + R)
    (hgrad : gradLapf = -((2 : ℝ) • (H *ᵥ v))) (hR : 0 ≤ R) :
    2 / (n : ℝ) * (v ⬝ᵥ v) ^ 2 ≤ lapF + 2 * (v ⬝ᵥ ((2 : ℝ) • (H *ᵥ v))) := by
  -- The trace bound, in the form `(tr H)² / n ≤ |H|²`, rewritten with `tr H = -F`.
  have htrace := RicciFlow.LinearAlgebra.TraceInequalities.trace_sq_div_card_le_sum_sq H
  rw [htr, neg_sq] at htrace
  -- The cross term: `⟨v, ∇Δf⟩ = -⟨v, ∇F⟩`.
  have hcross : v ⬝ᵥ gradLapf = -(v ⬝ᵥ ((2 : ℝ) • (H *ᵥ v))) := by
    rw [hgrad, dotProduct_neg]
  have h2 : 2 / (n : ℝ) * (v ⬝ᵥ v) ^ 2 = 2 * ((v ⬝ᵥ v) ^ 2 / n) := by ring
  rw [h2]
  linarith

end RicciFlow.Analysis.LogBochner
