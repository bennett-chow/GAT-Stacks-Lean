/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapDescentTopology
import DifferentialGeometry.Topology.Manifold.Quotient
import Mathlib.Topology.Covering.Deck

/-!
# Smooth scalar descent through the genuine deck group

Deck transformations of a local diffeomorphism are smooth. Transitivity of the
actual deck group on each fiber identifies its invariant smooth functions with
the natural fiber-constant submodule. Quotient covering maps supply this
transitivity through their given geometric group action.
-/

noncomputable section
open scoped Manifold ContDiff
open Set

namespace deck
variable {X Y : Type*} [TopologicalSpace X]
/-- The genuine deck transformations act transitively on each fiber. -/
def FiberTransitive (p : X → Y) : Prop :=
  ∀ x y, p x = p y → ∃ d : deck p, d • x = y
end deck

namespace IsQuotientCoveringMap
variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] [MulAction G X] {p : X → Y}

/-- A quotient covering action makes the genuine deck group transitive on fibers. -/
theorem deck_fiberTransitive (h : IsQuotientCoveringMap p G) : deck.FiberTransitive p := by
  let : ContinuousConstSMul G X := h.toContinuousConstSMul
  intro x y hxy
  obtain ⟨g, hg⟩ := h.apply_eq_iff_mem_orbit.mp hxy.symm
  let d : deck p := ⟨Homeomorph.smul g, by ext z; exact h.map_smul g⟩
  exact ⟨d, hg⟩
end IsQuotientCoveringMap

namespace deck
variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {p : M → N}

/-- Deck transformations of a smooth local diffeomorphism are smooth. -/
theorem contMDiff (hp : IsLocalDiffeomorph I J ∞ p) (d : deck p) :
    ContMDiff I I ∞ (d : M ≃ₜ M) :=
  hp.contMDiff_of_continuous_of_comp d.val.continuous
    (by simpa only [deck.comp_eq d] using hp.contMDiff) le_rfl

/-- A genuine deck homeomorphism, equipped with the smoothness forced by the projection. -/
def diffeomorph (hp : IsLocalDiffeomorph I J ∞ p) (d : deck p) :
    Diffeomorph I I M M ∞ where
  toEquiv := d.val.toEquiv
  contMDiff_toFun := contMDiff hp d
  contMDiff_invFun := contMDiff hp d⁻¹

/-- The smooth deck transformation is the original action on points. -/
@[simp] theorem diffeomorph_apply (hp : IsLocalDiffeomorph I J ∞ p) (d : deck p) (x : M) :
    diffeomorph hp d x = d • x := rfl
end deck

namespace SmoothMapTopology
variable {E E' N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace N] [ChartedSpace E N]
  [TopologicalSpace M] [ChartedSpace E' M]

/-- Smooth scalar functions invariant under every genuine deck transformation. -/
def deckInvariant (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯) :
    Submodule ℝ C^∞⟮𝓘(ℝ, E), N; ℝ⟯ where
  carrier := {f | ∀ d : deck π, ∀ x, f (d • x) = f x}
  zero_mem' := fun _ _ => rfl
  add_mem' hf hg := by intro d x; exact congrArg₂ (· + ·) (hf d x) (hg d x)
  smul_mem' a f hf := by intro d x; exact congrArg (a * ·) (hf d x)

/-- Membership means invariance under each actual deck transformation. -/
@[simp] theorem mem_deckInvariant (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (f : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) :
    f ∈ deckInvariant π ↔ ∀ d : deck π, ∀ x, f (d • x) = f x := Iff.rfl

/-- Fiber transitivity identifies deck invariance with constancy on projection fibers. -/
theorem deckInvariant_eq_fiberConstant (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hreg : deck.FiberTransitive π) : deckInvariant π = fiberConstant π := by
  ext f
  constructor
  · intro hf x y hxy
    obtain ⟨d, rfl⟩ := hreg x y hxy
    exact (hf d x).symm
  · intro hf d x
    exact hf _ _ (deck.proj_smul d x)

/-- The genuine deck-invariant smooth functions form a closed subspace of the actual
scalar smooth topology. -/
theorem isClosed_deckInvariant [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N]
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯) :
    IsClosed (deckInvariant π : Set C^∞⟮𝓘(ℝ, E), N; ℝ⟯) := by
  have heval (x : N) : Continuous fun f : C^∞⟮𝓘(ℝ, E), N; ℝ⟯ => f x :=
    continuous_eval.comp (continuous_id.prodMk continuous_const)
  change IsClosed {f : C^∞⟮𝓘(ℝ, E), N; ℝ⟯ | ∀ d : deck π, ∀ x, f (d • x) = f x}
  simp only [ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun x => isClosed_eq (heval (d • x)) (heval x)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E') ∞ M]

/-- Canonical pullback is a continuous linear equivalence onto the actual deck-invariant
smooth functions whenever the deck group acts transitively on the projection fibers. -/
def deckPullbackContinuousLinearEquiv
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π) :
    C^∞⟮𝓘(ℝ, E'), M; ℝ⟯ ≃L[ℝ] deckInvariant π :=
  (pullbackContinuousLinearEquiv π hπ hsurj).trans
    (ContinuousLinearEquiv.ofEq (fiberConstant π) (deckInvariant π)
      (deckInvariant_eq_fiberConstant π hreg).symm)

/-- The deck-invariant equivalence sends a function to its actual pullback. -/
@[simp] theorem deckPullbackContinuousLinearEquiv_apply
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (f : C^∞⟮𝓘(ℝ, E'), M; ℝ⟯) (x : N) :
    (deckPullbackContinuousLinearEquiv π hπ hsurj hreg f).val x = f (π x) := rfl

/-- The inverse equivalence descends values along every lift of a point. -/
@[simp] theorem deckPullbackContinuousLinearEquiv_symm_apply
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (F : deckInvariant π) (x : N) :
    (deckPullbackContinuousLinearEquiv π hπ hsurj hreg).symm F (π x) = F.val x :=
  pullbackContinuousLinearEquiv_symm_apply π hπ hsurj _ x
end SmoothMapTopology
