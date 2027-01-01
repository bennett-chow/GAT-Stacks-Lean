import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.Field

/-! # Toy refutation check for the splitting children S1/S2/S3 (Lane C)

`CentredLimitSpacetimeSplittingSplitChildren.lean` (read only, owned by another worker) closes
`CentredLimitSpacetimeSplittingStatement` over (S1) `CentredPastTiedLimitStatement`, (S2)
`CentredPastTiedLinesStatement` (over the Theorem 15.50 premises (iv), (v)) and (S3)
`PastSplittingActionStatement`. Self-contained toys; the conclusion shape of (S3) is already
tested in `SpacetimeSplittingToyRefute001.lean`.

* (S1) `past_times_covered`: the rows' splitting maps live from `zᵢ - δᵢ⁻¹`; row time
  `zᵢ + 1/2 + s` is covered eventually for every past `s`, since `δᵢ → 0⁺`. So a limit on all
  of `ℛ_{<-1/2}` is consistent (no fixed past cut-off).
* (S2) `no_line_through_hole`: **the identities alone do not give complete lines.** On the
  punctured plane `ℝ² \ {0}` the coordinate `y₀ = x₀` has unit gradient and zero Hessian, but no
  `1`-Lipschitz curve `γ` with `γ 0 = (-1, 0)` and `y₀(γ σ) = -1 + σ` avoids the hole (in the
  Euclidean metric it is forced through `0` at `σ = 1`). So (S2) needs a global input: it binds
  `Thm1550CompletenessStatement` (Theorem 15.50 (v)) and the ties, which it does. A slice of the
  true limit cannot have such a hole (singular set of codimension `4`), which is that premise.
* (S3) `timeConst_needs_dt`: `y(x, t) = x₀ + t` on the static flat flow has orthonormal gradient,
  zero Hessian and complete lines on every slice, but is not constant along static worldlines;
  the `∂_𝔱 y∞ = 0` clause of `PastChartIdentities`, which (S3) assumes, is load-bearing for the
  `timeConst` and `chart` clauses.

Verdict: no counterexample to S1/S2/S3; each binds the input its toy shows is needed.
-/

noncomputable section

namespace RicciFlowToy.SpacetimeSplitChildrenCheck

open Filter Topology

theorem past_times_covered (δ : ℕ → ℝ) (hpos : ∀ i, 0 < δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) (z : ℕ → ℝ) (s : ℝ) :
    ∀ᶠ i in atTop, z i - (δ i)⁻¹ ≤ z i + 1 / 2 + s := by
  have h' : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hδ, Eventually.of_forall hpos⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp h'
  filter_upwards [hinv.eventually_ge_atTop (-(1 / 2 + s))] with i hi
  simp only [Function.comp_apply] at hi
  linarith

theorem no_line_through_hole (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (h0 : γ 0 0 = -1) (h1 : γ 0 1 = 0) (hlip : LipschitzWith 1 γ)
    (hy : ∀ σ, γ σ 0 = -1 + σ) : γ 1 = 0 := by
  have hd : dist (γ 1) (γ 0) ≤ 1 := by simpa [Real.dist_eq] using hlip.dist_le_mul 1 0
  have hsq : dist (γ 1) (γ 0) ^ 2 ≤ 1 := by
    have := dist_nonneg (x := γ 1) (y := γ 0)
    nlinarith
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, hy 1, h0,
    h1] at hsq
  have hz : γ 1 1 = 0 := by nlinarith [sq_nonneg (γ 1 1)]
  ext i
  fin_cases i
  · simp [hy 1]
  · simp [hz]

theorem timeConst_needs_dt :
    ¬ ∀ (x : EuclideanSpace ℝ (Fin 2)) (t t' : ℝ), x 0 + t = x 0 + t' := by
  intro h
  have := h 0 0 1
  norm_num at this

end RicciFlowToy.SpacetimeSplitChildrenCheck
