/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatIsometricActionMoveBoundChildren

/-! # Child of (β1a-2): the growth of a Killing generator on a flat manifold

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138
(the flow-out of the level set, lines 7140–7144). The frozen (β1a-2)
`FlatKillingActionGrowthStatement` (`FlatIsometricActionMoveBoundChildren.lean`) is closed in
`FlatKillingActionGrowthProof.lean` over the single child below. The orbit-speed bound
`d(x, Φ(x, s • v)) ≤ |s| |K v(x)|` and the subadditivity in `v` that reduces the growth of all
generators to the two basis generators are proved there, with no further child.

## Refutation pass

* Flatness is needed: the hyperbolic translation of `ℍ²` has a generator growing exponentially.
* Completeness is not needed: the bound is only asked where `d(x₀, x) < ⊤`, which supplies
  `C¹` paths from `x₀` of length `≤ d(x₀, x) + 1`, inside the component of `x₀`.
* Not vacuous: translations of `ℝ^d` (`B = 0`), rotations of `ℝ²` (`A = 0`, `B = 1`).
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (β1a-2-i): a Killing generator grows at most linearly on a flat manifold.** On a flat
Riemannian manifold, let `ψ` be a jointly continuous `ℝ`-action by distance-preserving maps whose
orbits `t ↦ ψ(x, t)` are integral curves of a smooth vector field `X`. Then
`|X(x)| ≤ A + B d(x₀, x)` wherever `d(x₀, x) < ⊤`.

*Route.* `ψ(·, t)` is the flow of `X`, hence smooth, and a smooth distance-preserving map has an
isometric derivative, so `X` is Killing. On a flat manifold `∇²X = R(·, X) = 0`, so `∇X` is
parallel and `|∇X|` is constant along paths. Along a `C¹` path from `x₀` of length
`≤ d(x₀, x) + 1` (`edistOf_iInf`), `|X|` grows at rate `≤ |∇X|`, so
`|X(x)| ≤ |X(x₀)| + |∇X(x₀)| (d(x₀, x) + 1)`.

*Refute verdict.* True (as above; the paper refute of (β1a-2) found the route sound). -/
def FlatKillingFieldGrowthStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ ψ : M × ℝ → M, Continuous ψ → (∀ x, ψ (x, 0) = x) →
      (∀ x s t, ψ (ψ (x, s), t) = ψ (x, s + t)) →
      (∀ x x' t, riemannianEDistOf g (ψ (x, t)) (ψ (x', t)) = riemannianEDistOf g x x') →
    ∀ X : (x : M) → TangentSpace (𝓡 d) x,
      ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
        (fun x : M => (⟨x, X x⟩ : TangentBundle (𝓡 d) M)) →
      (∀ x, IsMIntegralCurve (fun t : ℝ => ψ (x, t)) X) →
    ∀ x₀ : M, ∃ A B : ℝ, ∀ x, riemannianEDistOf g x₀ x ≠ ⊤ →
      Real.sqrt (g.inner x (X x) (X x)) ≤ A + B * (riemannianEDistOf g x₀ x).toReal

end RicciFlow.Bamler.Structure
