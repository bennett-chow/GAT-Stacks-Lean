/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.MaurerCartan
import RicciFlow.Topology.Covering.DeckTower
import DifferentialGeometry.Topology.Covering.DeckDiffeomorph

/-! # Actual coframe transformation of the full composite deck group

The actual descended deck action and the chain rule transfer the original
coframe law through the covering map. A fixed coefficient equivalence is
retained explicitly, so no unrelated model norms are identified.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Function Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace LieGroup
variable {E P Q L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K T : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace T]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ P K}
  {J' : ModelWithCorners ℝ Q T}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [PreconnectedSpace G]
  {X B : Type*} [TopologicalSpace X] [ChartedSpace K X]
  [TopologicalSpace B] [ChartedSpace T B]
  {Γ : Type*} [Group Γ] [MulAction Γ X] [ContMDiffConstSMul J ∞ Γ X]

/-- The actual full deck group of a smooth regular covering tower transforms
the Maurer--Cartan form by the original constant coframe action, conjugated
through the exact coefficient equivalence. -/
theorem maurerCartan_deckTower
    (p : G → X) (hp : IsLocalDiffeomorph I J ∞ p)
    (π : X → B) (hπ : IsQuotientCoveringMap π Γ)
    (hπsmooth : IsLocalDiffeomorph J J' ∞ π)
    (omega : ∀ x : X, TangentSpace J x →L[ℝ] L) (A : E ≃L[ℝ] L)
    (hcoframe : ∀ g v, omega (p g) (mfderiv I J p g v) = A (maurerCartan (I := I) g v))
    (ρ : Γ → L →L[ℝ] L)
    (htransform : ∀ a x v, omega (a • x) (mfderiv J J (fun y : X => a • y) x v) =
      ρ a (omega x v))
    (d : coveringDeckGroup (π ∘ p)) (g : G) (v : TangentSpace I g) :
    maurerCartan (I := I) (d • g) (mfderiv I I (fun x : G => d • x) g v) =
      A.symm (ρ (hπ.deckProjection hp.contMDiff.continuous 1 d)
        (A (maurerCartan g v))) := by
  let a := hπ.deckProjection hp.contMDiff.continuous 1 d
  have hq : IsLocalDiffeomorph I J' ∞ (π ∘ p) :=
    fun x => (hp x).comp J' (P := B) (hπsmooth (p x))
  have hd : ContMDiff I I ∞ (fun x : G => d • x) := coveringDeckGroup_contMDiff hq d
  have hmap : (fun x : G => p (d • x)) = (fun x => a • p x) :=
    funext (hπ.deckProjection_apply hp.contMDiff.continuous 1 d)
  have hchain : mfderiv I J p (d • g) (mfderiv I I (fun x : G => d • x) g v) =
      mfderiv J J (fun x : X => a • x) (p g) (mfderiv I J p g v) := by
    have hl := congrArg (fun T => T v) (mfderiv_comp (I' := I) g
      (hp.contMDiff.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp)))
    have hr := congrArg (fun T => T v) (mfderiv_comp (I' := J) g
      ((contMDiff_const_smul (I := J) (n := ∞) a).mdifferentiableAt (by simp))
      (hp.contMDiff.mdifferentiableAt (by simp)))
    exact hl.symm.trans ((congrArg (fun f : G → X => mfderiv I J f g v) hmap).trans hr)
  apply A.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change A (maurerCartan (I := I) (d • g) _) = ρ a (A (maurerCartan (I := I) g v))
  rw [← hcoframe, hchain]
  have hbase := congrFun hmap g
  have homega := congrArg (fun x : X => (show P →L[ℝ] L from omega x)) hbase
  change (show P →L[ℝ] L from omega (p (d • g)))
    (mfderiv J J (fun x : X => a • x) (p g) (mfderiv I J p g v)) = _
  rw [homega]
  exact (htransform a (p g) (mfderiv I J p g v)).trans
    (congrArg (ρ a) (hcoframe g v))

end LieGroup
