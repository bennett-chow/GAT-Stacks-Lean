/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.SuperRicciFlow
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula

/-!
# The Bochner inequality and the super Ricci flow inequality

Ingredients of the `Φ`-gradient estimate [7, Theorem 4.1] along an evolving metric, used for
Property (6) in the proof of Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, Theorem 3.36.

- `two_ricci_add_two_inner_gradFun_laplacian_le`: for every metric,
  `2 Ric(∇f, ∇f) + 2 ⟨∇f, ∇Δf⟩ ≤ Δ|∇f|²`. This is DifferentialGeometry's Bochner identity with
  the Hessian term dropped.
- `IsSuperRicciFlowOn.neg_two_ricci_le_of_hasDerivAt`: at a time with a neighbourhood inside
  `J`, any derivative of `r ↦ g_r(v, v)` is at least `-2 Ric_{g_t}(v, v)`.

In the evolution of `|∇w|²_{g_t}` the two combine. The term `-(∂_t g)(∇w, ∇w)` from
differentiating the inverse metric and the curvature term from Bochner give
`-(∂_t g + 2 Ric)(∇w, ∇w) ≤ 0`.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- **Bochner inequality.** For every metric, `2 Ric(∇f, ∇f) + 2 ⟨∇f, ∇Δf⟩ ≤ Δ|∇f|²`. -/
theorem two_ricci_add_two_inner_gradFun_laplacian_le (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    2 * ricciTensor (I := I) g x (gradFun (I := I) g f x) (gradFun (I := I) g f x) +
        2 * g.inner x (gradFun (I := I) g f x)
          (gradFun (I := I) g (ΔG (I := I) g ⟨f, hf⟩) x) ≤
      ΔG (I := I) g ⟨normGradSqFun (I := I) g f, normGradSqFun_contMDiff g hf⟩ x := by
  rw [bochner_pointwise_concrete_metric g hf x]
  linarith [chartHessFrobeniusSq_nonneg g hf x]

omit [NeZero (Module.finrank ℝ E)] in
/-- **The super Ricci flow inequality at an interior time.** If `J` is a neighbourhood of `t`
and `r ↦ g_r(v, v)` has derivative `q` at `t`, then `-2 Ric_{g_t}(v, v) ≤ q`. -/
theorem IsSuperRicciFlowOn.neg_two_ricci_le_of_hasDerivAt {g : ℝ → SmoothRiemannianMetric I M}
    {J : Set ℝ} (h : IsSuperRicciFlowOn g J) {t : ℝ} (hJ : J ∈ 𝓝 t) (x : M)
    (v : TangentSpace I x) {q : ℝ} (hq : HasDerivAt (fun r => (g r).inner x v v) q t) :
    -2 * ricciTensor (I := I) (g t) x v v ≤ q := by
  obtain ⟨q', hq', hle⟩ := h t (mem_of_mem_nhds hJ) x v
  rw [hq.unique (hq'.hasDerivAt hJ)]
  exact hle

end RicciFlow.Geometry

end
