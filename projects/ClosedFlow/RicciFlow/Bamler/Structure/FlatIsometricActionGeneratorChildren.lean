/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatIsometricActionMoveBoundChildren

/-! # Children of (β1a-1), the generators of isometric `ℝ²`-actions on flat manifolds

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138
(the flow-out of the level set). The frozen (β1a-1) `FlatIsometricActionGeneratorStatement`
(`FlatIsometricActionMoveBoundChildren.lean`) is closed by
`flatIsometricActionGenerator_of_children` over two children, with the generator taken to be the
canonical orbit velocity `flatIsometricActionVelocity Φ v x = (d/dt)|₀ Φ(x, t • v)`:

* (β1a-1c) `FlatIsometricActionOrbitDifferentiableStatement`: every orbit `t ↦ Φ(x, t • v)` is
  differentiable at `t = 0`;
* (β1a-1d) `FlatIsometricActionVelocitySmoothStatement`: the orbit velocity is a smooth section of
  the tangent bundle.

The assembly is real: the integral-curve clause at time `t` follows from (β1a-1c) at the point
`Φ(x, t • v)`, by the group law `Φ(x, s • v) = Φ(Φ(x, t • v), (s - t) • v)` and the chain rule.

Two route children for (β1a-1c) and (β1a-1d) are frozen here as well; they are not used by the
assembly:

* (β1a-1a) `FlatChartDistanceStatement`: flat charts in which the Riemannian distance is the
  Euclidean distance;
* (β1a-1b) `LocalMazurUlamStatement`: a distance-preserving map of a convex open subset of `ℝ^d`
  is the restriction of an affine isometry.

## Recon (library)

Mathlib has the global Mazur–Ulam theorem (`IsometryEquiv.toRealAffineIsometryEquiv`,
`IsometryEquiv.toRealLinearIsometryEquivOfMapZero`, the midpoint lemma
`IsometryEquiv.midpoint_fixed`), all for bijective isometries of whole spaces. The dependency has
normal charts (`normalChartAt`, a `C¹` `PartialDiffeomorph`) and the radial comparison
`eventually_riemannianEDistOf_eq_normal_norm` (distance from the centre only). No flat-chart,
local Mazur–Ulam, or Lie-group regularity (continuous homomorphisms are smooth) result exists.

## Refutation pass

* `Φ` need not be smooth: each `Φ(·, v)` is a distance-preserving bijection with inverse
  `Φ(·, -v)`, so it is affine in flat charts by (β1a-1a)–(β1a-1b); `M` need not be complete.
* For small `v` the affine parts `(A(v), b(v))` form a continuous local homomorphism into the
  Euclidean group, which is smooth (Cartan / one-parameter subgroups `exp (t X)`); hence the orbits
  are smooth in `(x, t)` and the velocity is affine in flat coordinates.
* Disconnected `M` is harmless: orbits are connected.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The orbit velocity -/

/-- The velocity at `t = 0` of the orbit `t ↦ Φ(x, t • v)`. It is the junk value `0` when the
orbit is not differentiable at `0`. -/
def flatIsometricActionVelocity {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (Φ : M × EuclideanSpace ℝ (Fin 2) → M)
    (v : EuclideanSpace ℝ (Fin 2)) (x : M) : TangentSpace (𝓡 d) x :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => Φ (x, t • v)) (0 : ℝ) (1 : ℝ)

/-! ## The children -/

/-- **Route child (β1a-1a, generic): flat charts are distance-Euclidean.** On a flat Riemannian
manifold every point has a smooth chart with convex image in which the Riemannian distance equals
the Euclidean distance.

*Route.* Vanishing curvature makes a parallel orthonormal frame exist near `x₀`; its dual coframe
is closed (torsion-free), so locally exact, giving coordinates with `g = δ`. Equivalently the
exponential map at `x₀` is a local Riemannian isometry (Jacobi fields are linear), and
`normalChartAt` is such a chart once upgraded from `C¹` to `C^∞`. Restrict to the preimage of
`B(0, r)` where the chart covers `B(0, 3r)`: a curve leaving the larger ball has length `≥ 4r`,
the segment gives `≤`, and curves inside have length at least the Euclidean distance.
Size: 300–400.

*Refute verdict.* True (Riemann's theorem; no completeness used, the chart is local). Not vacuous
(`ℝ^d`, the identity chart). -/
def FlatChartDistanceStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ x₀ : M, ∃ Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
        (EuclideanSpace ℝ (Fin d)) ∞,
      x₀ ∈ Ψ.source ∧ Convex ℝ Ψ.target ∧
        ∀ y ∈ Ψ.source, ∀ y' ∈ Ψ.source, riemannianEDistOf g y y' = edist (Ψ y) (Ψ y')

/-- **Route child (β1a-1b, generic): local Mazur–Ulam.** A distance-preserving map from a convex
open subset of `ℝ^d` into `ℝ^d` is the restriction of an affine isometry of `ℝ^d`.

*Route.* Midpoint characterisation, as in Mathlib's `IsometryEquiv.midpoint_fixed` but local:
in the strictly convex space `ℝ^d`, `m = midpoint x y` is the unique point with
`d(x, m) = d(m, y) = d(x, y) / 2`, so `f` preserves midpoints of points of `U`. Continuity and
dyadic density make `f` affine along segments in `U`; with `x₀ ∈ U`, `h ↦ f(x₀ + h) - f(x₀)` is
additive and homogeneous near `0`, so extends to a linear `L`, isometric on a ball, hence a
`LinearIsometryEquiv` (finite dimension). The global theorem does not apply directly (`f` is not
a bijection of `ℝ^d`). Size: 150–250.

*Refute verdict.* True; convexity is needed only for the midpoints (an open connected `U` also
works, by a chain of balls). The empty `U` is trivial. -/
def LocalMazurUlamStatement : Prop :=
  ∀ (d : ℕ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    IsOpen U → Convex ℝ U → (∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) = dist x y) →
    ∃ A : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d), EqOn f A U

/-- **Child (β1a-1c, generic): orbits are differentiable.** On a flat Riemannian manifold, for a
jointly continuous `ℝ²`-action by distance-preserving maps, every orbit `t ↦ Φ(x, t • v)` is
differentiable at `t = 0`.

*Route.* Take a flat chart `Ψ` at `x` ((β1a-1a)) and `ε > 0` with `Φ(y, w) ∈ Ψ.source` for `y`
near `x` and `|w| < ε` (continuity). By (β1a-1b), `Ψ ∘ Φ(·, w) ∘ Ψ⁻¹ = A(w)` near `Ψ x`, an
affine isometry; `w ↦ A(w)` is continuous and `A(w + w') = A(w) A(w')` for small `w, w'` (`hadd`),
a continuous local one-parameter group `t ↦ A(t • v)` in `O(d) ⋉ ℝ^d ⊆ GL(d + 1)`, which is
`exp (t X_v)` (continuous one-parameter subgroups of a matrix group are smooth). Then
`Ψ(Φ(x, t • v)) = exp (t X_v) (Ψ x)` is smooth in `t`. Size: 250–350 (shared with (β1a-1d)).

*Refute verdict.* True; not vacuous (translations of `ℝ^d`). -/
def FlatIsometricActionOrbitDifferentiableStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ Φ : M × EuclideanSpace ℝ (Fin 2) → M, Continuous Φ → (∀ x, Φ (x, 0) = x) →
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') →
    ∀ x v, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => Φ (x, t • v)) (0 : ℝ)

/-- **Child (β1a-1d, generic): the orbit velocity is smooth.** On a flat Riemannian manifold, for a
jointly continuous `ℝ²`-action by distance-preserving maps, `x ↦ (d/dt)|₀ Φ(x, t • v)` is a smooth
section of the tangent bundle.

*Route.* As in (β1a-1c): near `x`, in the flat chart `Ψ`, `Ψ(Φ(y, t • v)) = exp (t X_v) (Ψ y)`
for `y` near `x` and `|t|` small, so the velocity is `X_v (Ψ y)`, an affine vector field in flat
coordinates, hence smooth in `Ψ` and so in the manifold charts (`Ψ` is a `C^∞` partial
diffeomorphism; transfer through `mfderiv Ψ⁻¹`). Size: 150–250 beyond (β1a-1c).

*Refute verdict.* True; not vacuous (rotations of `ℝ²`: the velocity `J y` is linear). -/
def FlatIsometricActionVelocitySmoothStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ Φ : M × EuclideanSpace ℝ (Fin 2) → M, Continuous Φ → (∀ x, Φ (x, 0) = x) →
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') →
    ∀ v, ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun x : M => (⟨x, flatIsometricActionVelocity Φ v x⟩ : TangentBundle (𝓡 d) M))

/-! ## The assembly -/

/-- Each orbit has derivative the orbit velocity at its current point, given differentiability
of all orbits at `0` and the group law. -/
private theorem FlatGenChildren.hasMFDerivAt_orbit {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (Φ : M × EuclideanSpace ℝ (Fin 2) → M)
    (hadd : ∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w))
    (hD : ∀ x v, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => Φ (x, t • v)) (0 : ℝ))
    (x : M) (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun s : ℝ => Φ (x, s • v)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (flatIsometricActionVelocity Φ v (Φ (x, t • v)))) := by
  set y := Φ (x, t • v) with hy
  have hfun : (fun s : ℝ => Φ (x, s • v)) =
      (fun s : ℝ => Φ (y, s • v)) ∘ (fun s : ℝ => s - t) := by
    funext s
    simp only [Function.comp_apply, hy, hadd, ← add_smul, add_sub_cancel]
  have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun s : ℝ => Φ (y, s • v)) (t - t)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (flatIsometricActionVelocity Φ v y)) := by
    rw [sub_self]
    refine (hD y v).hasMFDerivAt.congr_mfderiv ?_
    apply ContinuousLinearMap.ext_ring
    exact (one_smul ℝ (flatIsometricActionVelocity Φ v y)).symm
  have htr : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  rw [hfun]
  exact (HasMFDerivAt.comp (f := fun s : ℝ => s - t) t h0 htr).congr_mfderiv
    (ContinuousLinearMap.ext_ring rfl)

/-- **(β1a-1) over (β1a-1c) and (β1a-1d).** The generator is the orbit velocity. -/
theorem flatIsometricActionGenerator_of_children
    (hdiff : FlatIsometricActionOrbitDifferentiableStatement.{u})
    (hsmooth : FlatIsometricActionVelocitySmoothStatement.{u}) :
    FlatIsometricActionGeneratorStatement.{u} := by
  intro d _ M _ _ _ _ g hflat Φ hΦ h0 hadd hiso
  refine ⟨flatIsometricActionVelocity Φ, hsmooth d M g hflat Φ hΦ h0 hadd hiso, ?_⟩
  intro x v t
  exact FlatGenChildren.hasMFDerivAt_orbit Φ hadd (hdiff d M g hflat Φ hΦ h0 hadd hiso) x v t

end RicciFlow.Bamler.Structure
