/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapter
import RicciFlow.Geometry.Manifold.IsolatedPoints

/-!
# Local flow limits in dimension `0`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 in the case `n = 0`. Journal Definition 9.11 allows regular charts of dimension `0`,
and the local smooth limit of the first step of the proof of Lemma 9.23 must then be taken in
dimension `0`. The adapter `LocalFlowLimitAdapter` (DifferentialGeometry's local Hamilton
compactness theorem) needs dimension `n ≥ 1`; in dimension `0` no compactness theorem is needed.

On a manifold modelled on a zero space (for instance `ℝ⁰ = EuclideanSpace ℝ (Fin 0)`) every
tangent space is zero, so all Riemannian metrics coincide (their inner products vanish), the
Ricci tensor vanishes, every constant family is a Ricci flow, and every `C^m` distance between
metrics is `0`. The manifold is discrete, so connected components are points, and the closed
ball of any radius about a point `y` (a subset of the component of `y`, since distances between
components are infinite) is `{y}`. The static point is therefore a local flow limit of every
sequence, for every window and all radii.

## Main results

- `metric_inner_eq_zero_of_subsingleton`, `metric_eq_of_subsingleton`: on a manifold modelled on
  a zero space the inner products of a Riemannian metric vanish, and any two Riemannian metrics
  are equal.
- `isRicciFlowOn_const_of_subsingleton`: a metric on such a manifold, constant in time, is a Ricci
  flow on all of `ℝ`.
- `subsingleton_connectedComponentOpen_of_subsingleton`, and its case
  `subsingleton_connectedComponentOpen_of_fin_zero` (**L4c-1a**): on a manifold modelled on a
  one-point space every connected component is a point.
- `LocalFlowLimit.staticPoint`: **the static point as a local flow limit.** For metric families
  `g i` on pointed manifolds `(M i, y i)` modelled on a zero space, every window `s < t` and all
  radii `r, R`, an explicit `LocalFlowLimit g y hst r R`: the subsequence is the identity, the
  limit manifold is the model space, the domain is all of it, and every chart is the constant map
  onto the connected component `{y i}`. This generalises the example `pointLimit` of
  `Lemma923MapRealizationExamples` (one fixed family on `ℝ⁰`, fixed window and radii).
- `nonempty_localFlowLimit_of_subsingleton`, and its case `nonempty_localFlowLimit_of_fin_zero`
  (**L4c-1b**): in dimension `0` every local flow limit problem has a solution.
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry

universe u

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- **On a manifold modelled on a zero space the inner products of a Riemannian metric vanish**:
the tangent spaces are zero. -/
theorem metric_inner_eq_zero_of_subsingleton (G : SmoothRiemannianMetric I N) (x : N)
    (v w : TangentSpace I x) : G.inner x v w = 0 := by
  have : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
  rw [Subsingleton.elim v 0, map_zero, zero_apply]

/-- **On a manifold modelled on a zero space there is only one Riemannian metric**: two metrics
have the same (vanishing) inner products. -/
theorem metric_eq_of_subsingleton (G G' : SmoothRiemannianMetric I N) : G = G' :=
  SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [metric_inner_eq_zero_of_subsingleton, metric_inner_eq_zero_of_subsingleton]

end Metric

/-- **A metric on a manifold modelled on a zero space, constant in time, is a Ricci flow** on all
of `ℝ`: the time derivative and the Ricci tensor both vanish. -/
theorem isRicciFlowOn_const_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Subsingleton E] {N : Type*}
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) N) : IsRicciFlowOn (fun _ => G) univ :=
  isRicciFlowOn_of_isOpen isOpen_univ ordConnected_univ
    (fun _ _ _ _ _ => metricFamilySmoothOn_stationary _ _) fun t _ x v w => by
      have : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (Subsingleton E)
      have h0 : -2 * ricciTensor (I := 𝓘(ℝ, E)) G x v w = 0 := by
        rw [Subsingleton.elim v 0]
        simp
      exact h0 ▸ hasDerivAt_const t _

/-- **On a manifold modelled on a one-point space every connected component is a point**: the
manifold is discrete (`ChartedSpace.discreteTopology`), so its connected components are
singletons. -/
theorem subsingleton_connectedComponentOpen_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] [Subsingleton H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] (x : N) : Subsingleton (connectedComponentOpen (I := I) x) := by
  have : DiscreteTopology N := ChartedSpace.discreteTopology H N
  exact (isPreconnected_connectedComponent (x := x)).subsingleton.coe_sort

/-- **L4c-1a: on a manifold modelled on `ℝ⁰` every connected component is a point.** -/
theorem subsingleton_connectedComponentOpen_of_fin_zero {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] (x : N) :
    Subsingleton (connectedComponentOpen (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) x) :=
  have := subsingleton_euclideanSpace_of_eq_zero (n := 0) rfl
  subsingleton_connectedComponentOpen_of_subsingleton x

namespace LocalFlowLimitAdapter

section Static

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Subsingleton E]

/-- **The chart of the static point**: the constant map of the zero space `E` onto the connected
component of a point `y` (a point, `subsingleton_connectedComponentOpen_of_subsingleton`), as a
partial diffeomorphism, sending `0` to `y`. -/
def staticPointChart {N : Type*} [TopologicalSpace N] [ChartedSpace E N] (y : N) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (connectedComponentOpen (I := 𝓘(ℝ, E)) y) ∞ where
  toFun _ := connectedComponentPoint (I := 𝓘(ℝ, E)) y
  invFun _ := 0
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ _ :=
    have := subsingleton_connectedComponentOpen_of_subsingleton (I := 𝓘(ℝ, E)) y
    Subsingleton.elim _ _
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := contMDiffOn_const
  contMDiffOn_invFun := contMDiffOn_const

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]

/-- **The static point as a local flow limit.** For metric families `g i` on pointed manifolds
`(M i, y i)` modelled on a zero space `E`, every window `s < t` and all radii `r, R`: the
subsequence is the identity, the limit manifold is `E` with its Euclidean metric, the domain is
all of `E` and its centre is `0`, every chart is the constant map onto the connected component
of `y i` (`staticPointChart`), and the limit flow is constant. The closed `r`-ball of `g i t`
about `y i` lies in the component of `y i`, which is `{y i}`; the image of the domain is `{y i}`,
in every closed ball about `y i`; all metrics coincide, so the pulled-back families and the limit
flow agree and every `C^m` distance vanishes. -/
def LocalFlowLimit.staticPoint (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i))
    (y : ∀ i, M i) {s t : ℝ} (hst : s < t) (r R : ℝ) : LocalFlowLimit g y hst r R where
  sub := id
  strictMono_sub := strictMono_id
  Q := E
  metric := euclideanMetric
  domain := ⊤
  center := 0
  chart k := staticPointChart (y k)
  isCompact_closure_domain := Set.subsingleton_of_subsingleton.isCompact
  center_mem := mem_univ _
  closure_subset_source _ := subset_univ _
  chart_center _ := rfl
  closedBall_subset k z hz := by
    have hz' := mem_connectedComponentOpen_of_mem_closedBall (g k t) (y k) hz
    have h := subsingleton_connectedComponentOpen_of_subsingleton (I := 𝓘(ℝ, E)) (y (id k))
    exact ⟨⟨z, hz'⟩, ⟨0, mem_univ _, @Subsingleton.elim _ h _ _⟩, rfl⟩
  image_subset k := by
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
    change riemannianEDistOf (g k t) (y k) (y k) ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  pullback _ _ := (euclideanMetric (E := E)).restrictOpen ⊤
  pullback_inner _ _ _ _ _ := by
    rw [metric_inner_eq_zero_of_subsingleton, metric_inner_eq_zero_of_subsingleton]
  limit _ := (euclideanMetric (E := E)).restrictOpen ⊤
  limit_terminal := rfl
  isSolutionOn_limit :=
    (isRicciFlowOn_const_of_subsingleton _).isSolutionOn_closed (by linarith) (subset_univ _)
  tendsto _ _ _ _ hε := ⟨0, fun _ _ _ _ => (metricDerivNormSupOn_self _ _ _ _).trans_lt hε⟩

/-- **In dimension `0` every local flow limit problem has a solution**, for manifolds modelled
on any zero space: the static point `LocalFlowLimit.staticPoint`. -/
theorem nonempty_localFlowLimit_of_subsingleton
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i) {s t : ℝ} (hst : s < t)
    (r R : ℝ) : Nonempty (LocalFlowLimit g y hst r R) :=
  ⟨LocalFlowLimit.staticPoint g y hst r R⟩

end Static

/-- **L4c-1b: every sequence of metric families on pointed manifolds modelled on `ℝ⁰` has a
local flow limit**, for every window `s < t` and all radii `r, R`: the static point
(`LocalFlowLimit.staticPoint`, generalising `pointLimit` of `Lemma923MapRealizationExamples`). -/
theorem nonempty_localFlowLimit_of_fin_zero {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 0)) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (M i)] [∀ i, T2Space (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (M i)) (y : ∀ i, M i)
    {s t : ℝ} (hst : s < t) (r R : ℝ) : Nonempty (LocalFlowLimit g y hst r R) :=
  have := subsingleton_euclideanSpace_of_eq_zero (n := 0) rfl
  nonempty_localFlowLimit_of_subsingleton g y hst r R

end LocalFlowLimitAdapter

end RicciFlow.Geometry

end
