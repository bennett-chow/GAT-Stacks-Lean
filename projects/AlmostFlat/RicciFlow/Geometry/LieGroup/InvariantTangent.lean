/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Sébastien Gouëzel, Bennett Chow (Codex-assisted)
-/
/-
The smooth invariant-vector-field proof adapts Sébastien Gouëzel's proof in
Mathlib/Geometry/Manifold/GroupLieAlgebra.lean (copyright 2024), at the pinned
Mathlib commit c55e6e786f49471c72fbddbec5415808896aec1e.
Those portions retain their Apache 2.0 license.
-/
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import DifferentialGeometry.Bundle.Equiv
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic

/-!
# Smooth left translation trivializes a Lie group's tangent bundle

The maps are the actual differentials of left multiplication. This extends the
fixed `C²` invariant-vector-field API to all smoothness orders for a smooth Lie
group and bundles the tangent maps as continuous linear equivalences.
-/

noncomputable section
open Bundle Function Manifold Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- Invariant vector fields on a smooth Lie group are smooth, not merely `C²`. -/
theorem contMDiff_mulInvariantVectorField_smooth (v : GroupLieAlgebra I G) :
    ContMDiff I I.tangent ∞
      (fun g : G => (mulInvariantVectorField v g : TangentBundle I G)) := by
  let fg : G → TangentBundle I G := fun g => TotalSpace.mk' E g 0
  have sfg : ContMDiff I I.tangent ∞ fg := contMDiff_zeroSection _ _
  let fv : G → TangentBundle I G := fun _ => TotalSpace.mk' E 1 v
  have sfv : ContMDiff I I.tangent ∞ fv := contMDiff_const
  let F₁ : G → TangentBundle I G × TangentBundle I G := fun g => (fg g, fv g)
  have S₁ : ContMDiff I (I.tangent.prod I.tangent) ∞ F₁ := sfg.prodMk sfv
  let F₂ : TangentBundle I G × TangentBundle I G → TangentBundle (I.prod I) (G × G) :=
    (equivTangentBundleProd I G I G).symm
  have S₂ : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (I.prod I) (G × G) → TangentBundle I G :=
    tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2)
  have S₃ : ContMDiff (I.prod I).tangent I.tangent ∞ F₃ :=
    (contMDiff_mul I ∞).contMDiff_tangentMap (by simp)
  have S := (S₃.comp S₂).comp S₁
  convert! S with g
  · simp [F₁, F₂, F₃, fg, fv]
  · simp only [comp_apply, tangentMap, F₃, F₂, F₁, fg, fv]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    simp only [mulInvariantVectorField]
    change _ = (mfderiv I I (fun z : G => z * 1) g) 0 +
      (mfderiv I I (fun z : G => g * z) 1) v
    simp only [map_zero, zero_add]

namespace LieGroup

/-- Left multiplication as an actual smooth diffeomorphism. -/
def mulLeftDiffeomorph (g : G) : G ≃ₘ^∞⟮I, I⟯ G where
  toEquiv := Equiv.mulLeft g
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left

/-- Differential of left multiplication at the identity. -/
def leftTranslateTangentEquiv (g : G) : GroupLieAlgebra I G ≃L[ℝ] TangentSpace I g :=
  (mulLeftDiffeomorph (I := I) g).mfderivToContinuousLinearEquiv (by simp) 1

@[simp]
theorem leftTranslateTangentEquiv_apply (g : G) (v : GroupLieAlgebra I G) :
    leftTranslateTangentEquiv (I := I) g v = mulInvariantVectorField v g := rfl

omit [LieGroup I ∞ G] in
/-- An invariant field has its prescribed value at the identity. -/
@[simp]
theorem mulInvariantVectorField_one (v : GroupLieAlgebra I G) :
    mulInvariantVectorField v (1 : G) = v := by
  change mfderiv I I (fun x : G => 1 * x) 1 v = v
  rw [show (fun x : G => 1 * x) = id from funext one_mul, mfderiv_id]
  rfl

/-- Differentiating left multiplication carries an invariant field to itself. -/
theorem mfderiv_mul_left_mulInvariantVectorField (a g : G) (v : GroupLieAlgebra I G) :
    mfderiv I I (fun h : G => a * h) g (mulInvariantVectorField v g) =
      mulInvariantVectorField v (a * g) := by
  have ha : MDifferentiableAt I I (fun h : G => a * h) (g * 1) :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I I (fun h : G => g * h) 1 :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have he := congrArg (fun T => T v) (mfderiv_comp (I' := I) 1 ha hg)
  change mfderiv I I ((fun h : G => a * h) ∘ (fun h : G => g * h)) 1 v =
    mfderiv I I (fun h : G => a * h) (g * 1)
      (mfderiv I I (fun h : G => g * h) 1 v) at he
  rw [mul_one, show (fun h : G => a * h) ∘ (fun h : G => g * h) =
    (fun h : G => a * g * h) from funext fun h => (mul_assoc a g h).symm] at he
  exact he.symm

variable [FiniteDimensional ℝ E]

/-- The actual left-translation tangent maps form a smooth bundle homomorphism. -/
theorem contMDiff_leftTranslateTangentEquiv :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun g : G => (⟨g, (leftTranslateTangentEquiv (I := I) g).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun g : G => (Bundle.Trivial G E) g →L[ℝ]
            TangentSpace I g))) := by
  intro g₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  have h := (Bundle.contMDiffAt_section (IB := I) (F := E)
    (E := TangentSpace I) g₀).mp
    ((contMDiff_mulInvariantVectorField_smooth (I := I) v) g₀)
  apply h.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace I) g₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) g₀)] with g hg
  suffices hs : (trivializationAt E (TangentSpace I) g₀).linearMapAt ℝ g
      (mulInvariantVectorField v g) =
      ((trivializationAt E (TangentSpace I) g₀) ⟨g, mulInvariantVectorField v g⟩).2 by
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.symmL_trivialization, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply]
    exact hs
  rw [(trivializationAt E (TangentSpace I) g₀).coe_linearMapAt_of_mem hg]

/-- The inverse tangent maps, i.e. left trivialization, are smooth as a bundle map. -/
theorem contMDiff_leftTranslateTangentEquiv_symm :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun g : G => (⟨g, (leftTranslateTangentEquiv (I := I) g).symm.toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun g : G => TangentSpace I g →L[ℝ] (Bundle.Trivial G E) g))) := by
  have h := (contMDiff_leftTranslateTangentEquiv (I := I) (G := G)).clm_bundle_inverse
    (V₁ := Bundle.Trivial G E) (V₂ := TangentSpace I)
    (fun g => ContinuousLinearMap.isInvertible_equiv)
  apply h.congr
  intro g
  apply TotalSpace.mk_inj.mpr
  exact (ContinuousLinearMap.inverse_equiv (leftTranslateTangentEquiv (I := I) g)).symm

end LieGroup
