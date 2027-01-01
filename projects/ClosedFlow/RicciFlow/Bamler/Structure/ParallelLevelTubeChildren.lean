/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildren
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Children of child 7a-3(ii-a), the normal tube of a parallel level

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
("the normal exponential map `Σ⁰∞ × B²_ρ → ℛ_{-1/2}`").

The frozen `ParallelLevelTubeStatement` (`CentredLimitFiberTubeChildren.lean`) is closed by
`parallelLevelTube_of_children`. The tube is taken explicitly: `U` is the open
`ρ/4`-neighbourhood `{z | ∃ x ∈ Σ, d(x, z) < ρ/4}` of the component `Σ` of `{f = 0}` through
`x₀`, so that the three children speak of one and the same `U` (no second choice of tube). The
children, all generic Riemannian and row-free:

* `ParallelLevelTubeFiberStatement`: the fiber `{f = 0} ∩ U` is preconnected (it is `Σ`);
* `ParallelLevelTubeRetractionStatement`: a `1`-Lipschitz retraction of `U` onto its fiber, for
  the intrinsic distance of `U`;
* `ParallelLevelTubeBallStatement`: the `ρ/8`-balls of `U` about fiber points are relatively
  compact in `U`.

The common geometry (for the three routes): the gradients `∇f_a` are parallel (vanishing
Hessian), hence Killing and pairwise commuting; `f : M → ℝᵏ` is `1`-Lipschitz (orthonormal
gradients); from a point within `ρ/4` of `Σ` the joint flow `Φ_v` of the `∇f_a` exists for
`|v| < ρ/2` (flow lines are unit-speed geodesics and stay in a relatively compact `ρ`-ball about
a point of `Σ`), and `E(x, v) = Φ_v(x)` is an isometry from the Riemannian product
`Σ × B^k_{ρ/4}` onto `U`, with `f(E(x, v)) = v`.

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `hBoot` or any other
forbidden row binder.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child 7a-3(ii-a-1): the fiber of the tube is the level component** (generic Riemannian;
Bamler III arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7142). With the hypotheses of
`ParallelLevelTubeStatement` and `U` the open `ρ/4`-neighbourhood of the component `Σ` of
`{f = 0}` through `x₀`, the fiber `{f = 0} ∩ U` is preconnected.

*Route.* `Σ ⊆ U` (`d(x, x) = 0`). Conversely let `z ∈ U ∩ {f = 0}`, `d(x, z) < ρ/4`, `x ∈ Σ`.
Join `x` to `z` by a curve `γ` of length `< ρ/4` (`exists_lt_of_edistOf_lt`); `|f(γ s)| < ρ/4`
(`f` is `1`-Lipschitz, `riemannianDistance_toReal_lipschitz`-type bound along `γ`), so the joint
flow `s ↦ Φ_{-f(γ s)}(γ s)` exists (Mathlib `exists_isMIntegralCurveAt_of_contMDiffAt`,
continued while in the compact `closure B(x, ρ)`; uniqueness `isMIntegralCurve_eq_of_contMDiff`)
and is a continuous path in `{f = 0}` from `x` to `z`; so `z ∈ Σ`. Thus the fiber is `Σ`, whose
preimage in `U` is preconnected (`isPreconnected_connectedComponentIn`, the subtype inducing
map). Size: 150–250 (the flow-back path ~120).

*Refute verdict.* Not vacuous (`M = ℝ⁴`, `f` two coordinates, `Σ` a plane, `U` its slab of
width `ρ/4`). Not over-strong: the parallel Hessian is what forces `Φ` to preserve `{f = c}`
fibers isometrically; for a merely regular level two components can come within `ρ/4` (two
circles `{|z| = 1}` and `{|z| = 1 + ρ/8}` of `f = (|z| - 1)(|z| - 1 - ρ/8)`, not orthonormal),
and then the fiber of the neighbourhood is disconnected. `k = 0`: `Σ` is the component of `x₀`,
`U = Σ`. Quantifier order: the statement is for every `U` with the given carrier. -/
def ParallelLevelTubeFiberStatement : Prop :=
  ∀ (d k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (f : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) →
    (∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (f a) x = 0) →
    ∀ x₀ : M, (∀ a, f a x₀ = 0) → ∀ ρ : ℝ, 0 < ρ →
    (∀ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      IsCompact (closure (riemannianBallOf g x ρ))) →
    ∀ U : Opens M, (U : Set M) = {z | ∃ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4)} →
    IsPreconnected {z : U | ∀ a, f a (z : M) = 0}

/-- **Child 7a-3(ii-a-2): the `1`-Lipschitz retraction of the tube** (generic Riemannian; Bamler
III arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7142, the normal exponential map). With `U` as
in `ParallelLevelTubeFiberStatement`, there is `π : U → U` onto `{f = 0} ∩ U`, fixing it, and
`1`-Lipschitz for the intrinsic distance of `U` (`g.restrictOpen U`).

*Route.* `π(z) = Φ_{-f(z)}(z)`, the flow back along the commuting parallel fields (existence as in
child (ii-a-1), which also shows `π z ∈ Σ ⊆ U`). `E(x, v) = Φ_v(x)` is a local isometry from the
Riemannian product `Σ × B^k_{ρ/4}` (Killing flows preserve `g` and the `∇f_a`; `dE(X, w) = dΦ_v X +
Σ w_a ∇f_a`, orthogonal splitting), bijective onto `U` (`f(E(x, v)) = v` and the flow back is
unique), hence an isometry of length structures. For a curve in `U`, `π ∘ γ = E(pr₁(E⁻¹ γ), 0)` has
speed `≤ |γ'|`, so `d_U(π z, π z') ≤ d_U(z, z')` (`edistOf_iInf`). Reuse: Mathlib integral curves
(`exists_isMIntegralCurveAt_of_contMDiffAt`, `isMIntegralCurve_eq_of_contMDiff`), the Killing
identity of `neg_lieDerivMetric_eq_neg_killing_sum`, `riemannianEDistOf_le_restrictOpen`. Size:
300–400 (flows of parallel fields ~150, product isometry and the speed bound ~150-250); next split
if needed: (a) the joint flow and `f(Φ_v x) = f(x) + v`; (b) the speed bound.

*Refute verdict.* Not vacuous (`ℝ⁴`, `f` two coordinates, `π` the orthogonal projection of the
slab onto the plane). Not over-strong: the bound is for the intrinsic distance of `U`, where the
product is a length product (`B^k_{ρ/4}` convex); for the ambient distance of `M` it could fail
(curves leaving `U`). `k = 0`: `π = id`. Quantifier order: `π` after `U`. -/
def ParallelLevelTubeRetractionStatement : Prop :=
  ∀ (d k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (f : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) →
    (∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (f a) x = 0) →
    ∀ x₀ : M, (∀ a, f a x₀ = 0) → ∀ ρ : ℝ, 0 < ρ →
    (∀ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      IsCompact (closure (riemannianBallOf g x ρ))) →
    ∀ U : Opens M, (U : Set M) = {z | ∃ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4)} →
    ∃ π : U → U, (∀ z a, f a (π z : M) = 0) ∧ (∀ z : U, (∀ a, f a (z : M) = 0) → π z = z) ∧
      ∀ z z', riemannianEDistOf (g.restrictOpen U) (π z) (π z') ≤
        riemannianEDistOf (g.restrictOpen U) z z'

/-- **Child 7a-3(ii-a-3): the small balls of the tube about its fiber are relatively compact**
(generic Riemannian; Bamler III arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7142, "complete").
With `U` as in `ParallelLevelTubeFiberStatement`, every `ρ/8`-ball of `U` (intrinsic distance)
about a point of `{f = 0} ∩ U` has compact closure in `U`.

*Route.* `d_M ≤ d_U` (`riemannianEDistOf_le_restrictOpen`), so `B_U(z, ρ/8)` lies in
`B_M(z, ρ)`, whose closure is compact (`z ∈ Σ` by child (ii-a-1)'s argument). The `M`-closure of
`B_U(z, ρ/8)` stays in `U`: a limit `y` of `yₙ = E(xₙ, vₙ)`, `|vₙ| < ρ/8`, has `|f(y)| ≤ ρ/8` and
`Φ_{-f(y)}(y) = lim xₙ ∈ Σ` (continuity of the flow; `Σ` is closed, a component of a closed set,
`isClosed_connectedComponentIn`-type), so `d(Φ_{-f(y)}(y), y) ≤ ρ/8 < ρ/4`. Then the closure in
`U` is the preimage of the compact `M`-closure
(`Topology.IsEmbedding.closure_eq_preimage_closure_image`, `Subtype.isCompact_iff`). Size: 150–250.

*Refute verdict.* Not vacuous (`ℝ⁴` slab: the closure of the ball is a compact convex body inside
the open slab of width `ρ/4`). Not over-strong: the radius `ρ/8 < ρ/4` keeps the closure off the
boundary of `U`; radius `ρ/4` would fail (the closed ball reaches `∂U`). Quantifier order: the
radius `ρ/8` is uniform over the fiber. -/
def ParallelLevelTubeBallStatement : Prop :=
  ∀ (d k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (f : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) →
    (∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (f a) x = 0) →
    ∀ x₀ : M, (∀ a, f a x₀ = 0) → ∀ ρ : ℝ, 0 < ρ →
    (∀ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      IsCompact (closure (riemannianBallOf g x ρ))) →
    ∀ U : Opens M, (U : Set M) = {z | ∃ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4)} →
    ∀ z : U, (∀ a, f a (z : M) = 0) →
      IsCompact (closure (riemannianBallOf (g.restrictOpen U) z (ρ / 8)))

/-- **Child 7a-3(ii-a) over its children.** The tube is the open `ρ/4`-neighbourhood of `Σ`
(a union of open balls, `continuous_riemannianEDist`); it contains `x₀` and lies within `ρ` of
`Σ`; children (ii-a-1)–(ii-a-3) give the fiber, the retraction and `δ = ρ/8`. -/
theorem parallelLevelTube_of_children (hfib : ParallelLevelTubeFiberStatement.{u})
    (hret : ParallelLevelTubeRetractionStatement.{u})
    (hbal : ParallelLevelTubeBallStatement.{u}) :
    ParallelLevelTubeStatement.{u} := by
  intro d k _ M _ _ _ _ _ g f hsm hON hHess x₀ hx₀ ρ hρ hcb
  have hset : {z : M | ∃ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4)} =
      ⋃ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀, riemannianBallOf g x (ρ / 4) := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, riemannianBallOf]
  have hopen : IsOpen {z : M | ∃ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4)} := by
    rw [hset]
    exact isOpen_biUnion fun x _ =>
      isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g x)
        continuous_const
  let U : Opens M := ⟨_, hopen⟩
  have hU : (U : Set M) = {z : M | ∃ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4)} := rfl
  have hx₀S : x₀ ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀ := mem_connectedComponentIn hx₀
  have hx₀U : x₀ ∈ U := by
    change x₀ ∈ (U : Set M)
    rw [hU]
    refine ⟨x₀, hx₀S, ?_⟩
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨π, hπ0, hπfix, hπlip⟩ := hret d k M g f hsm hON hHess x₀ hx₀ ρ hρ hcb U hU
  refine ⟨U, hx₀U, ?_, hfib d k M g f hsm hON hHess x₀ hx₀ ρ hρ hcb U hU, π, hπ0, hπfix,
    hπlip, ρ / 8, by positivity, hbal d k M g f hsm hON hHess x₀ hx₀ ρ hρ hcb U hU⟩
  intro z hz
  change z ∈ (U : Set M) at hz
  rw [hU] at hz
  obtain ⟨x, hx, hxz⟩ := hz
  exact ⟨x, hx, lt_of_lt_of_le hxz (ENNReal.ofReal_le_ofReal (by linarith))⟩

end RicciFlow.Bamler.Structure
