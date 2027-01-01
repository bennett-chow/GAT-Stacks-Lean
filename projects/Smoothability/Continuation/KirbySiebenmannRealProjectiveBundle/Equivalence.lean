import Continuation.KirbySiebenmannRealProjectiveBundle.Quotient

/-! The original linear equivalence transports both topologies on real lines. -/
noncomputable section
open scoped LinearAlgebra.Projectivization
namespace Projectivization
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Linear isomorphisms act on real lines by applying the given map to a representative. -/
def realCongr (e : E ≃ₗ[ℝ] F) : ℙ ℝ E ≃ ℙ ℝ F where
  toFun := map e.toLinearMap e.injective
  invFun := map e.symm.toLinearMap e.symm.injective
  left_inv l := by
    induction l using Projectivization.ind with
    | h v _ => exact congrArg (mk' ℝ) (Subtype.ext (e.symm_apply_apply v))
  right_inv l := by
    induction l using Projectivization.ind with
    | h v _ => exact congrArg (mk' ℝ) (Subtype.ext (e.apply_symm_apply v))

@[simp] theorem realCongr_mk (e : E ≃ₗ[ℝ] F) (v : E) (hv : v ≠ 0) :
    realCongr e (mk ℝ v hv) = mk ℝ (e v) (e.map_ne_zero_iff.mpr hv) := rfl

variable [TopologicalSpace E] [TopologicalSpace F]

theorem continuous_map_real [ContinuousConstSMul ℝ E] (A : E →L[ℝ] F)
    (hA : Function.Injective A) : Continuous (map A.toLinearMap hA) := by
  apply (isOpenQuotientMap_real_mk' (E := E)).isQuotientMap.continuous_iff.mpr
  let f (z : {v : E // v ≠ 0}) : {w : F // w ≠ 0} :=
    ⟨A z.val, fun he => z.property (hA (he.trans (map_zero A).symm))⟩
  have hf : Continuous f := (A.continuous.comp continuous_subtype_val).subtype_mk _
  exact (continuous_coinduced_rng (f := mk' ℝ (V := F))).comp hf

def realHomeomorph [ContinuousConstSMul ℝ E] [ContinuousConstSMul ℝ F]
    (e : E ≃L[ℝ] F) : ℙ ℝ E ≃ₜ ℙ ℝ F where
  toEquiv := realCongr e.toLinearEquiv
  continuous_toFun := continuous_map_real e.toContinuousLinearMap e.injective
  continuous_invFun := continuous_map_real e.symm.toContinuousLinearMap e.symm.injective

end Projectivization
