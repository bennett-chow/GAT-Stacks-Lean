/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ProductDifferential
import RicciFlow.Geometry.Manifold.CoframeLocalDiffeomorph
import DifferentialGeometry.Topology.Covering.SmoothLift
import Mathlib.Analysis.Convex.Contractible

/-! # Actual curve lifts through a coframe-compatible covering

Compatibility of the actual derivative with the two coframes derives the
local-diffeomorphism property. The existing covering lift then has the given
base path's C¹ regularity and exactly the same coframe velocity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [I.Boundaryless]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

/-- An actual C¹ base path lifts through the given covering, from the given
point, with exactly the original coframe velocity in the Lie-group model.
No local-diffeomorphism hypothesis is needed in addition to compatibility. -/
theorem exists_C1_lift_preserving_coframe_velocity
    (p : G → M) (hp : ContMDiff I J ∞ p) (hcover : IsCoveringMap p)
    (omega : ∀ x : M, TangentSpace J x ≃L[ℝ] E)
    (hcoframe : ∀ g : G,
      (omega (p g)).toContinuousLinearMap.comp (mfderiv I J p g) =
        (leftTranslateTangentEquiv (I := I) g).symm.toContinuousLinearMap)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J 1 γ)
    (g₀ : G) (hstart : p g₀ = γ 0) :
    ∃ ζ : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I 1 ζ ∧ ζ 0 = g₀ ∧
      (∀ t, p (ζ t) = γ t) ∧
      ∀ t, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ)) ζ t (1 : ℝ) =
        omega (γ t) (mfderiv 𝓘(ℝ, ℝ) J γ t (1 : ℝ)) := by
  have hps : IsLocalDiffeomorph I J ∞ p :=
    isLocalDiffeomorph_of_coframe_pullback p hp
      (fun g => (show TangentSpace I g ≃L[ℝ] E from
        (leftTranslateTangentEquiv (I := I) g).symm)) omega hcoframe
  obtain ⟨ζ, ⟨hζ₀, hpζ⟩, _⟩ := hcover.existsUnique_continuousMap_lifts
    ⟨γ, hγ.continuous⟩ (0 : ℝ) g₀ hstart
  have hζ : ContMDiff 𝓘(ℝ, ℝ) I 1 ζ :=
    DifferentialGeometry.Topology.contMDiff_one_of_lift_through_localDiffeomorph
      hps hγ ζ (fun t => congrFun hpζ t)
  refine ⟨ζ, hζ, hζ₀, (fun t => congrFun hpζ t), ?_⟩
  intro t
  have hc := mfderiv_comp t (hp.mdifferentiableAt (x := ζ t) (by simp))
    (hζ.mdifferentiableAt (x := t) (by norm_num))
  have hd : (show ℝ →L[ℝ] P from mfderiv 𝓘(ℝ, ℝ) J γ t) =
      (mfderiv I J p (ζ t)).comp (mfderiv 𝓘(ℝ, ℝ) I ζ t) :=
    (congrArg (fun f : ℝ → M => (show ℝ →L[ℝ] P from mfderiv 𝓘(ℝ, ℝ) J f t))
      hpζ).symm.trans hc
  have hv := congrArg (fun T => T (mfderiv 𝓘(ℝ, ℝ) I ζ t (1 : ℝ)))
    (hcoframe (ζ t))
  have hw := congrArg (fun q : M => (show P →L[ℝ] E from
    (omega q).toContinuousLinearMap)) (congrFun hpζ t)
  calc
    leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ)) ζ t (1 : ℝ) =
        omega (p (ζ t)) ((mfderiv I J p (ζ t)).comp
          (mfderiv 𝓘(ℝ, ℝ) I ζ t) (1 : ℝ)) := hv.symm
    _ = omega (γ t) ((mfderiv I J p (ζ t)).comp
          (mfderiv 𝓘(ℝ, ℝ) I ζ t) (1 : ℝ)) :=
      congrArg (fun A : P →L[ℝ] E => A ((mfderiv I J p (ζ t)).comp
        (mfderiv 𝓘(ℝ, ℝ) I ζ t) (1 : ℝ))) hw
    _ = omega (γ t) (mfderiv 𝓘(ℝ, ℝ) J γ t (1 : ℝ)) :=
      congrArg (fun T : ℝ →L[ℝ] P => omega (γ t) (T 1)) hd.symm

end LieGroup
