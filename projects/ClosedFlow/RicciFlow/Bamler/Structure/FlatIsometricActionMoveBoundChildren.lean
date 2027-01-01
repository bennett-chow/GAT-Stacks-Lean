/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactChildren

/-! # Children of (β1a), the move bound of isometric `ℝ²`-actions on flat manifolds

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7144 (the flow-out of the level set). The frozen (β1a) `FlatIsometricActionMoveBoundStatement`
(`CentredLimitWindowFiberCompactChildren.lean`) is closed by
`flatIsometricActionMoveBound_of_children` over:

* (β1a-1) `FlatIsometricActionGeneratorStatement`: local affine rigidity and smoothness of the
  action, as smooth generators `K v` whose integral curves are the orbits `t ↦ Φ(x, t • v)`;
* (β1a-2) `FlatKillingActionGrowthStatement`: an action with smooth generators on a flat manifold
  moves points at most linearly in the distance to a base point.

## Recon (library)

Neither Mathlib nor the DifferentialGeometry package nor this repository has Myers–Steenrod,
Killing fields, or flat manifolds being locally Euclidean. Available: global Mazur–Ulam
(`IsometryEquiv.toRealAffineIsometryEquiv`), integral curves (`IsMIntegralCurve`, local existence
and uniqueness), and local equality of restricted distances
(`exists_mem_nhds_riemannianEDistOf_restrictOpen_eq`). Both children are therefore new
mathematics in Lean; the sizes below are estimates on that basis.

## Refutation pass

* `√|v|`-type moduli (`m_x(v) = |v| + √|v|`, continuous, subadditive, `Φ`-invariant): excluded
  by (β1a-1), since the generator makes `m_x(v) ≤ |K_v(x)|` linear in `v`.
* Flatness is needed in (β1a-2): a hyperbolic translation of `ℍ²` (times `ℝ`) has generators of
  exponential growth in the distance. Flatness is also used in (β1a-1) only through the flat
  charts; without it Myers–Steenrod still holds, but the route below is the flat one.
* Incompleteness: `M` need not be complete. (β1a-1) is local; (β1a-2) uses paths from `x₀` of
  length close to `d(x₀, x) < ⊤`, which exist without completeness.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-! ## The children -/

/-- **Child (β1a-1, generic): the action is smooth, with smooth generators.** On a flat Riemannian
manifold, a jointly continuous `ℝ²`-action by distance-preserving maps has, for every `v`, a smooth
vector field `K v` of which every orbit `t ↦ Φ(x, t • v)` is an integral curve.

*Route.* (a) Flat charts: near each point the exponential map is an isometry from a Euclidean ball,
and on a smaller ball `d_g` is the Euclidean distance (convexity of small balls, and
`exists_mem_nhds_riemannianEDistOf_restrictOpen_eq` for the comparison). (b) Local Mazur–Ulam: a
distance-preserving map from an open subset of `ℝ^d` into `ℝ^d` is the restriction of an affine
isometry (it preserves midpoints, by strict convexity). So for `v` small, `Φ(·, v)` is affine in
flat charts near `x`. (c) `v ↦ Φ(·, v)` is then a continuous local homomorphism into the Euclidean
group `O(d) ⋉ ℝ^d`, hence `t ↦ Φ(·, t • v)` is `exp(t X_v)` near `x`: smooth in `(x, t)`, with
generator `K v` affine in flat charts. Size: 350–450; if over, split (a)–(b) from (c).

*Refute verdict.* True; every distance-preserving map is locally affine in flat charts, with no
completeness or surjectivity used. Not vacuous (`ℝ^d`, translations: `K v` constant). -/
def FlatIsometricActionGeneratorStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ Φ : M × EuclideanSpace ℝ (Fin 2) → M, Continuous Φ → (∀ x, Φ (x, 0) = x) →
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') →
    ∃ K : EuclideanSpace ℝ (Fin 2) → (x : M) → TangentSpace (𝓡 d) x,
      (∀ v, ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
        (fun x : M => (⟨x, K v x⟩ : TangentBundle (𝓡 d) M))) ∧
      ∀ x v, IsMIntegralCurve (fun t : ℝ => Φ (x, t • v)) (K v)

/-- **Child (β1a-2, generic): the Killing growth bound.** On a flat Riemannian manifold, a jointly
continuous `ℝ²`-action by distance-preserving maps with smooth generators `K v` (orbits are integral
curves) satisfies `d(x, Φ(x, v)) ≤ (A + B d(x₀, x)) |v|` for `d(x₀, x) < ⊤`.

*Route.* The flows of `K v` are the isometries `Φ(·, t • v)`, smooth, so `K v` is Killing; on a
flat manifold `∇²K = R(·, K) = 0`, so `∇K v` is parallel and `|∇K v|` is constant. Along a `C¹`
path from `x₀` of length `≤ d(x₀, x) + 1` (`edistOf_iInf`), `|K v|` grows at rate `≤ |∇K v|`, so
`|K v(x)| ≤ |K v(x₀)| + |∇K v| (d(x₀, x) + 1)`. `K` is linear in `v` (from `hadd`, derivative of
`Φ(Φ(x, t • v), t • w)`), so with the basis `e₁, e₂` these are `≤ (A + B d(x₀, x)) |v|`. The orbit
`t ↦ Φ(x, t • v)`, `t ∈ [0, 1]`, has speed `|K v(Φ(x, t • v))| = |K v(x)|` (`dΦ` preserves `K v`
and `g`), so `d(x, Φ(x, v)) ≤ |K v(x)|`. Size: 350–450 (Killing identity in coordinates, the
parallel bound, the orbit length).

*Refute verdict.* True; the screw action on flat `ℝ²_u × ℝ²_ȳ` shows the `B` term is needed; the
hyperbolic example shows flatness is needed. Not vacuous (translations: `B = 0`). The `+ 1` slack
is absorbed into `A`. -/
def FlatKillingActionGrowthStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ Φ : M × EuclideanSpace ℝ (Fin 2) → M, Continuous Φ → (∀ x, Φ (x, 0) = x) →
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') →
    ∀ K : EuclideanSpace ℝ (Fin 2) → (x : M) → TangentSpace (𝓡 d) x,
      (∀ v, ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
        (fun x : M => (⟨x, K v x⟩ : TangentBundle (𝓡 d) M))) →
      (∀ x v, IsMIntegralCurve (fun t : ℝ => Φ (x, t • v)) (K v)) →
    ∀ x₀ : M, ∃ A B : ℝ, ∀ x v, riemannianEDistOf g x₀ x ≠ ⊤ →
      riemannianEDistOf g x (Φ (x, v)) ≤
        ENNReal.ofReal ((A + B * (riemannianEDistOf g x₀ x).toReal) * ‖v‖)

/-! ## The assembly -/

/-- **(β1a) over (β1a-1) and (β1a-2).** -/
theorem flatIsometricActionMoveBound_of_children
    (h1 : FlatIsometricActionGeneratorStatement.{u})
    (h2 : FlatKillingActionGrowthStatement.{u}) :
    FlatIsometricActionMoveBoundStatement.{u} := by
  intro d _ M _ _ _ _ g hflat Φ hΦ h0 hadd hiso
  obtain ⟨K, hK, hint⟩ := h1 d M g hflat Φ hΦ h0 hadd hiso
  exact h2 d M g hflat Φ hΦ h0 hadd hiso K hK hint

end RicciFlow.Bamler.Structure
