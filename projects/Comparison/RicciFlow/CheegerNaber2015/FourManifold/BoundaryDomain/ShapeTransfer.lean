/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.LevelForm
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt

/-! Naturality of the outward second fundamental form on a local metric patch. -/
noncomputable section
open Set Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace V₄ N]
  [IsManifold (𝓡 4) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The metric Hessian formula for the outward second form commutes with a local
isometry, on actual tangent vectors to a regular level. -/
theorem levelSecondForm_localPull (g : SmoothRiemannianMetric (𝓡 4) N) (φ : M → N)
    (hφ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ) (f : C^∞⟮𝓡 4, N; ℝ⟯)
    (x : M) (v w : TangentSpace (𝓡 4) x) (hreg : 0 < normGradSqFun g f (φ x))
    (ht : mfderiv (𝓡 4) 𝓘(ℝ) f (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x w) = 0) :
    levelSecondForm (localPullMetric g φ hφ) (f ∘ φ) x v w =
      levelSecondForm g f (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x v) (mfderiv (𝓡 4) (𝓡 4) φ x w) := by
  have hd := (hφ.contMDiff x).mdifferentiableAt (by simp)
  have hf := (f.contMDiff (φ x)).mdifferentiableAt (by simp)
  have hn := normGradSqFun_comp_of_pullback_inner (localPullMetric g φ hφ) g hd
    (fun u v => localPullMetric_inner g φ hφ x u v)
    ((hφ x).isInvertible_mfderiv (by simp)).surjective hf
  have ht' : mfderiv (𝓡 4) 𝓘(ℝ) (f ∘ φ) x w = 0 := (mfderiv_comp_apply x hf hd w).trans ht
  rw [levelSecondForm_eq_hessian _ (f.contMDiff.comp hφ.contMDiff) _ _ _ (hn ▸ hreg) ht',
    levelSecondForm_eq_hessian g f.contMDiff _ _ _ hreg ht,hn,hessFun_localPull g φ hφ f]

/-- Transfer from a neighborhood with its restricted Cartesian extension. All data used
to compute the second form are local to the selected patch. -/
theorem levelSecondForm_eq_on_metric_patch (G : SmoothRiemannianMetric (𝓡 4) V₄)
    (g : SmoothRiemannianMetric (𝓡 4) N) (U : Opens V₄) (φ : U → N)
    (hφ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ) (hG : G.restrictOpen U = localPullMetric g φ hφ)
    (F : C^∞⟮𝓡 4, V₄; ℝ⟯) (f : C^∞⟮𝓡 4, N; ℝ⟯) (heq : ∀ y : U, F y.val = f (φ y))
    (x : U) (v w : V₄) (hreg : 0 < normGradSqFun g f (φ x))
    (ht : mfderiv (𝓡 4) 𝓘(ℝ) f (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x w) = 0) :
    levelSecondForm G F x.val v w = levelSecondForm g f (φ x)
      (mfderiv (𝓡 4) (𝓡 4) φ x v) (mfderiv (𝓡 4) (𝓡 4) φ x w) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  let i := (Subtype.val : U → V₄)
  have hi : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i := isLocalDiffeomorph_subtype_val U
  have hgi : localPullMetric G i hi = G.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    rw [localPullMetric_inner,SmoothRiemannianMetric.restrictOpen_inner]
    simp only [i,mfderiv_subtype_val]; rfl
  have he : F ∘ i = f ∘ φ := funext heq
  have hi' := (hi.contMDiff x).mdifferentiableAt (by simp)
  have hφ' := (hφ.contMDiff x).mdifferentiableAt (by simp)
  have hgi' := normGradSqFun_comp_of_pullback_inner (localPullMetric G i hi) G hi'
    (fun a b => localPullMetric_inner G i hi x a b)
    ((hi x).isInvertible_mfderiv (by simp)).surjective
    (F.contMDiff.mdifferentiableAt (by simp))
  have hgφ := normGradSqFun_comp_of_pullback_inner (localPullMetric g φ hφ) g hφ'
    (fun a b => localPullMetric_inner g φ hφ x a b)
    ((hφ x).isInvertible_mfderiv (by simp)).surjective
    (f.contMDiff.mdifferentiableAt (by simp))
  rw [hgi,hG,he,hgφ] at hgi'
  have hw : mfderiv (𝓡 4) 𝓘(ℝ) F (i x) (mfderiv (𝓡 4) (𝓡 4) i x w) = 0 := by
    have h₁ := mfderiv_comp_apply x (F.contMDiff.mdifferentiableAt (by simp)) hi'
      (w : TangentSpace (𝓡 4) x)
    have h₂ := mfderiv_comp_apply x (f.contMDiff.mdifferentiableAt (by simp)) hφ'
      (w : TangentSpace (𝓡 4) x)
    rw [he] at h₁
    exact h₁.symm.trans (h₂.trans ht)
  have h := levelSecondForm_localPull G i hi F x v w (hgi' ▸ hreg) hw
  rw [hgi,hG,he,levelSecondForm_localPull g φ hφ f x v w hreg ht] at h
  simpa only [i,mfderiv_subtype_val] using! h.symm

end DifferentialGeometry.FourManifold
