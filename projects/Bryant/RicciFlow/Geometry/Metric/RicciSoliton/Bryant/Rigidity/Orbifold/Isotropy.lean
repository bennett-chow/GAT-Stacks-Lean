/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Fields
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # Invariance of smooth orbifold fields under the actual local group

Each isotropy element is a smooth change of the full uniformizing ball over the
identity on the quotient. Its action on the stabilizer at the center is conjugation.
Thus tensor and vector compatibility already imply the usual invariance formulas.
-/

set_option autoImplicit false
noncomputable section
open Manifold Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

theorem Chart.move_smooth (c : Chart X) (γ : Orthogonal) :
    ContMDiff model model ∞ (c.move γ) := by
  apply (ContMDiff.subtypeVal_comp_iff (ballOpen c.radius) (c.move γ)).mp
  exact γ.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val

/-- The genuine derivative of a linear action in a uniformizing ball. -/
theorem Chart.mfderiv_move_apply (c : Chart X) (γ : Orthogonal) (z : c.Domain) (v : V) :
    mfderiv model model (c.move γ) z v = γ v := by
  rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (ballOpen c.radius)]
  let L := γ.toContinuousLinearEquiv.toContinuousLinearMap
  change mfderiv model model (L ∘ (Subtype.val : c.Domain → V)) z v = _
  have hL : ContMDiff model model ∞ L := L.contDiff.contMDiff
  have hv : ContMDiff model model ∞ (Subtype.val : c.Domain → V) := contMDiff_subtype_val
  have h := mfderiv_comp z (hL.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
  have he := congrArg (fun T : V →L[ℝ] V => T v) h
  change _ = mfderiv model model L z.val
    (mfderiv model model (Subtype.val : c.Domain → V) z v) at he
  have he' := mfderiv_subtype_val_apply (I := model) (ballOpen c.radius) z v
  have hL' : mfderiv model model L z.val = L := (mfderiv_eq_fderiv).trans L.fderiv
  exact he.trans ((congrArg (fun w : V => mfderiv model model L z.val w) he').trans
    (congrArg (fun F : V →L[ℝ] V => F v) hL'))

/-- The action restricts to an ordinary smooth diffeomorphism of the whole chart. -/
def Chart.moveDiffeomorph (c : Chart X) (γ : Orthogonal) :
    c.Domain ≃ₘ⟮model, model⟯ c.Domain where
  toFun := c.move γ
  invFun := c.move γ.symm
  left_inv z := Subtype.ext (γ.symm_apply_apply z.val)
  right_inv z := Subtype.ext (γ.apply_symm_apply z.val)
  contMDiff_toFun := c.move_smooth γ
  contMDiff_invFun := c.move_smooth γ.symm

/-- Every group action is one of the coordinate changes in the compatibility law. -/
def Chart.moveChange (c : Chart X) (γ : c.group) : Change c c c.origin c.origin where
  lift := (c.moveDiffeomorph γ.val).toPartialDiffeomorph
  source := Set.mem_univ _
  at_base := Subtype.ext (map_zero γ.val)
  groupIso := MulAut.conj (⟨γ.val, γ.property, map_zero γ.val⟩ : c.stabilizer c.origin)
  over_base z _ := c.project_move γ z
  equivariant a z _ _ := by
    apply Subtype.ext
    change γ.val (a.val z.val) = γ.val (a.val (γ.val.symm (γ.val z.val)))
    rw [γ.val.symm_apply_apply]

/-- In local Euclidean coordinates a lifted vector transforms by the given group element. -/
theorem VectorField.move_eq (W : VectorField A) (p : X) (γ : (A.chart p).group)
    (z : (A.chart p).Domain) :
    W.lift p ((A.chart p).move γ.val z) = γ.val (W.lift p z) := by
  let c := A.chart p
  have hn := W.natural p p c.origin c.origin (c.moveChange γ) z (Set.mem_univ _)
  change mfderiv model model (c.move γ.val) z (W.lift p z) = W.lift p (c.move γ.val z) at hn
  exact hn.symm.trans (c.mfderiv_move_apply γ.val z _)

/-- The same explicit invariance holds for covariant two-tensors in both slots. -/
theorem TensorField.move_eq (S : TensorField A) (p : X) (γ : (A.chart p).group)
    (z : (A.chart p).Domain) (v w : V) :
    S.lift p ((A.chart p).move γ.val z) (vec2 (I := model) (γ.val v) (γ.val w)) =
      S.lift p z (vec2 (I := model) v w) := by
  let c := A.chart p
  have hn := S.natural p p c.origin c.origin (c.moveChange γ) z (Set.mem_univ _) v w
  change _ = S.lift p (c.move γ.val z) (vec2 (I := model)
    (mfderiv model model (c.move γ.val) z v) (mfderiv model model (c.move γ.val) z w)) at hn
  rw [c.mfderiv_move_apply, c.mfderiv_move_apply] at hn
  exact hn.symm

end BryantOrbifold
