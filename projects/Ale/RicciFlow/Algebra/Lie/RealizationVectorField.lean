/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.ExponentialRealization
import RicciFlow.Analysis.Calculus.CoframeBracket

/-! # The actual local vector-field realization of the original Lie algebra

These are inverse fields of the constructed exponential-integral coframe.
Their Lie-bracket identity is proved from that coframe's actual MC identity,
with the original additive group, bracket and coefficient core unchanged.
-/

noncomputable section
open Set
open scoped ContDiff
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace
private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

/-- The actual inverse-coframe field for a constant original Lie-algebra
coefficient. Its geometric domain is where `realizationForm` is invertible. -/
def realizationVectorField (v : L) (x : L) : L := (realizationForm x).inverse v

private theorem realizationInverse_contDiffOn :
    ContDiffOn ℝ ∞ (fun x : L => (realizationForm x).inverse)
      {x : L | (realizationForm x).IsInvertible} := by
  intro x hx
  exact (hx.contDiffAt_map_inverse.comp x contDiff_realizationForm.contDiffAt).contDiffWithinAt

private theorem realizationInverse_identities (x : L)
    (hx : (realizationForm x).IsInvertible) :
    (realizationForm x).comp (realizationForm x).inverse = ContinuousLinearMap.id ℝ L ∧
      (realizationForm x).inverse.comp (realizationForm x) = ContinuousLinearMap.id ℝ L := by
  obtain ⟨e, he⟩ := hx
  rw [← he, ContinuousLinearMap.inverse_equiv]
  constructor <;> ext v <;> simp

/-- Every constant coefficient gives a smooth actual inverse field on the
same invertibility domain; the domain is independent of the coefficient. -/
theorem contDiffOn_realizationVectorField (v : L) :
    ContDiffOn ℝ ∞ (realizationVectorField v)
      {x : L | (realizationForm x).IsInvertible} :=
  realizationInverse_contDiffOn.clm_apply contDiffOn_const

/-- The canonical ordinary vector-field bracket of the actual realization
fields equals the realization field of the original Lie bracket. -/
theorem lieBracket_realizationVectorField (u v : L) {x : L}
    (hx : (realizationForm x).IsInvertible) :
    VectorField.lieBracket ℝ (realizationVectorField u) (realizationVectorField v) x =
      realizationVectorField ⁅u, v⁆ x := by
  have hU : IsOpen {x : L | (realizationForm x).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage contDiff_realizationForm.continuous
  exact LocalCoframe.lieBracket_inverse_coframe realizationForm
    (fun x => (realizationForm x).inverse) continuousAdjoint hU
    (contDiff_realizationForm.differentiable (by simp)).differentiableOn
    (realizationInverse_contDiffOn.differentiableOn (by simp))
    (fun y hy => realizationInverse_identities y hy)
    (fun y _ => realizationForm_maurerCartan y) u v hx

end LieAlgebra
