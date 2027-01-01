/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# The partial operator one minus an inverse

For an injective bounded operator `R`, construct `1 - R⁻¹` on the actual range
of `R`. Its graph is closed. If `R` is self-adjoint with dense range, the partial
operator is self-adjoint in Mathlib's existing `LinearPMap` representation.
-/
noncomputable section
open Set
namespace ContinuousLinearMap
section General
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- The partial operator `1 - R⁻¹`, with domain exactly the range of `R`. -/
def oneSubInverse (R : X →L[𝕜] X) (hR : Function.Injective R) : X →ₗ.[𝕜] X where
  domain := R.range
  toFun := R.range.subtype - (LinearEquiv.ofInjective R.toLinearMap hR).symm.toLinearMap

/-- The shifted inverse acts by `R x - x` on a vector `R x`. -/
theorem oneSubInverse_apply (R : X →L[𝕜] X) (hR : Function.Injective R) (x : X) :
    R.oneSubInverse hR ⟨R x, ⟨x, rfl⟩⟩ = R x - x := by
  change R x - (LinearEquiv.ofInjective R.toLinearMap hR).symm
    ((LinearEquiv.ofInjective R.toLinearMap hR) x) = R x - x
  rw [LinearEquiv.symm_apply_apply]

/-- The graph of the shifted inverse is the closed equation `R (u - v) = u`. -/
theorem mem_oneSubInverse_graph (R : X →L[𝕜] X) (hR : Function.Injective R)
    (p : X × X) : p ∈ (R.oneSubInverse hR).graph ↔ R (p.1 - p.2) = p.1 := by
  let e := LinearEquiv.ofInjective R.toLinearMap hR
  have he (u : R.range) : R (e.symm u) = u := congrArg Subtype.val (e.apply_symm_apply u)
  rw [LinearPMap.mem_graph_iff]
  change (∃ u : R.range, (u : X) = p.1 ∧ (u : X) - e.symm u = p.2) ↔
    R (p.1 - p.2) = p.1
  constructor
  · rintro ⟨u, hu, hv⟩
    have hv' : (u : X) - e.symm u = p.2 := hv
    rw [← hu, ← hv', sub_sub_cancel, he]
  · intro hp
    let u : R.range := ⟨p.1, ⟨p.1 - p.2, hp⟩⟩
    have hi : e.symm u = p.1 - p.2 := hR ((he u).trans hp.symm)
    refine ⟨u, rfl, ?_⟩
    change p.1 - e.symm u = p.2
    rw [hi, sub_sub_cancel]

/-- The shifted inverse of an injective bounded operator is closed. -/
theorem oneSubInverse_isClosed (R : X →L[𝕜] X) (hR : Function.Injective R) :
    (R.oneSubInverse hR).IsClosed := by
  have hgraph : ((R.oneSubInverse hR).graph : Set (X × X)) =
      {p | R (p.1 - p.2) = p.1} := by
    ext p
    exact R.mem_oneSubInverse_graph hR p
  rw [LinearPMap.IsClosed, hgraph]
  exact isClosed_eq (R.continuous.comp (continuous_fst.sub continuous_snd)) continuous_fst

end General

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [InnerProductSpace 𝕜 X] [CompleteSpace X]

/-- A self-adjoint bounded operator has a symmetric shifted inverse. -/
theorem oneSubInverse_isFormalAdjoint (R : X →L[𝕜] X) (hR : Function.Injective R)
    (hself : IsSelfAdjoint R) :
    (R.oneSubInverse hR).IsFormalAdjoint (R.oneSubInverse hR) := by
  intro u v
  obtain ⟨x, hx⟩ := u.property
  obtain ⟨y, hy⟩ := v.property
  have hu : u = (⟨R x, ⟨x, rfl⟩⟩ : (R.oneSubInverse hR).domain) :=
    Subtype.ext hx.symm
  have hv : v = (⟨R y, ⟨y, rfl⟩⟩ : (R.oneSubInverse hR).domain) :=
    Subtype.ext hy.symm
  rw [hu, hv, R.oneSubInverse_apply, R.oneSubInverse_apply,
    inner_sub_left, inner_sub_right]
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself) x y
  exact congrArg (fun a => inner 𝕜 (R x) (R y) - a) hsym.symm

/-- Injectivity, self-adjointness, and dense range give a self-adjoint shifted inverse. -/
theorem oneSubInverse_isSelfAdjoint (R : X →L[𝕜] X)
    (hR : Function.Injective R) (hself : IsSelfAdjoint R) (hdense : DenseRange R) :
    IsSelfAdjoint (R.oneSubInverse hR) := by
  let A := R.oneSubInverse hR
  have hd : Dense (A.domain : Set X) := hdense
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself
  change A.adjoint = A
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    intro p hp
    obtain ⟨y, hy, hz⟩ := A.adjoint.mem_graph_iff.mp hp
    apply (R.mem_oneSubInverse_graph hR p).mpr
    rw [← hy, ← hz]
    apply ext_inner_right 𝕜
    intro x
    have hf := A.adjoint_isFormalAdjoint hd y ⟨R x, ⟨x, rfl⟩⟩
    change inner 𝕜 (A.adjoint y) (R x) =
      inner 𝕜 (y : X) (R.oneSubInverse hR ⟨R x, ⟨x, rfl⟩⟩) at hf
    rw [R.oneSubInverse_apply] at hf
    calc
      inner 𝕜 (R ((y : X) - A.adjoint y)) x =
          inner 𝕜 ((y : X) - A.adjoint y) (R x) := hsym _ _
      _ = inner 𝕜 (y : X) x := by
        rw [inner_sub_left, hf, inner_sub_right]
        abel
  · exact LinearPMap.IsFormalAdjoint.le_adjoint hd
      (R.oneSubInverse_isFormalAdjoint hR hself)
end ContinuousLinearMap
