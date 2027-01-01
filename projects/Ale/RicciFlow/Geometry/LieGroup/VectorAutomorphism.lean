/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.VectorExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # Integrating linear actions on vector groups

Every bounded linear endomorphism of a real Banach space gives a jointly smooth
action of the real vector group on its vector group. The action is the actual
convergent operator exponential, and its actual differentiated action is the
original endomorphism. No group automorphism or action is supplied as input.
-/

noncomputable section
open scoped Manifold ContDiff
open LieGroup

namespace Multiplicative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

private def expLinearEquiv (A : E →L[ℝ] E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.unitsEquiv ℝ E (NormedSpace.isUnit_exp A).unit

private theorem expLinearEquiv_apply (A : E →L[ℝ] E) (x : E) :
    expLinearEquiv A x = NormedSpace.exp A x := by
  change ((NormedSpace.isUnit_exp A).unit : E →L[ℝ] E) x = _
  rw [IsUnit.unit_spec]

/-- The real vector group acts by actual automorphisms through the exponential
of a prescribed bounded linear endomorphism. -/
def expLinearAction (A : E →L[ℝ] E) : Multiplicative ℝ →* MulAut (Multiplicative E) where
  toFun t := AddEquiv.toMultiplicative (expLinearEquiv (t.toAdd • A)).toLinearEquiv.toAddEquiv
  map_one' := by
    apply MulEquiv.ext
    intro x
    change expLinearEquiv ((0 : ℝ) • A) x.toAdd = x.toAdd
    rw [expLinearEquiv_apply, zero_smul, NormedSpace.exp_zero]
    rfl
  map_mul' s t := by
    apply MulEquiv.ext
    intro x
    change expLinearEquiv ((s.toAdd + t.toAdd) • A) x.toAdd =
      expLinearEquiv (s.toAdd • A) (expLinearEquiv (t.toAdd • A) x.toAdd)
    simp only [expLinearEquiv_apply]
    rw [add_smul, NormedSpace.exp_add_of_commute
      (((Commute.refl A).smul_left s.toAdd).smul_right t.toAdd)]
    rfl

@[simp] theorem expLinearAction_apply (A : E →L[ℝ] E)
    (t : Multiplicative ℝ) (x : Multiplicative E) :
    (expLinearAction A t x).toAdd = NormedSpace.exp (t.toAdd • A) x.toAdd :=
  expLinearEquiv_apply _ _

/-- The actual automorphism action is jointly smooth in time and space. -/
theorem contMDiff_expLinearAction (A : E →L[ℝ] E) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : Multiplicative ℝ × Multiplicative E => expLinearAction A p.1 p.2) := by
  have he : ContDiff ℝ ∞ (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp Set.univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  have ht : ContDiff ℝ ∞ (fun t : ℝ => NormedSpace.exp (t • A)) :=
    he.comp (contDiff_id.smul contDiff_const)
  have hp := (ht.comp contDiff_fst).clm_apply (contDiff_snd (E := ℝ) (F := E))
  have heq : (fun p : Multiplicative ℝ × Multiplicative E => expLinearAction A p.1 p.2) =
      (fun p : ℝ × E => NormedSpace.exp (p.1 • A) p.2) := by
    funext p
    exact expLinearAction_apply A p.1 p.2
  rw [heq]
  change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun p : ℝ × E => NormedSpace.exp (p.1 • A) p.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hp.contMDiff

/-- The actual identity differential of each group automorphism is its
operator exponential. -/
theorem homTangentMap_expLinearAction (A : E →L[ℝ] E) (t : Multiplicative ℝ) :
    homTangentMap (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (expLinearAction A t).toMonoidHom = NormedSpace.exp (t.toAdd • A) := by
  have he : (expLinearAction A t).toMonoidHom = linearGroupHom (NormedSpace.exp (t.toAdd • A)) := by
    apply MonoidHom.ext
    intro x
    exact expLinearAction_apply A t x
  rw [he, homTangentMap_linearGroupHom]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the actual action along the actual one-parameter curve of
the real vector group gives the prescribed scalar multiple of the operator. -/
theorem hasDerivAt_homTangentMap_expLinearAction (A : E →L[ℝ] E) (u : ℝ) (v : E) :
    HasDerivAt (F := E) (fun t => homTangentMap (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (expLinearAction A (oneParameterCurve (I := 𝓘(ℝ, ℝ))
        (G := Multiplicative ℝ) u t)).toMonoidHom v) (u • A v) 0 := by
  simp only [homTangentMap_expLinearAction, oneParameterCurve_eq, toAdd_ofAdd,
    smul_eq_mul]
  have h := (hasDerivAt_exp_smul_const' (u • A) (0 : ℝ)).clm_apply (hasDerivAt_const 0 v)
  simpa only [smul_smul, zero_mul, zero_smul, NormedSpace.exp_zero, mul_one,
    smul_apply, map_zero, add_zero] using! h

end Multiplicative
