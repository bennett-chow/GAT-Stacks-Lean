import Continuation.KirbySiebenmannRealProjectiveBundle.Quotient
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.LocalAtTarget

/-! Actual affine neighborhoods in the quotient topology of real projective space. -/
noncomputable section
open Set Topology
open scoped LinearAlgebra.Projectivization
namespace Projectivization
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F →L[ℝ] ℝ)

/-- The original lines transverse to the kernel of f. -/
def affineDomain : Set (ℙ ℝ F) := {p | ¬p.submodule ≤ f.ker}

theorem mk_mem_affineDomain (v : F) (hv : v ≠ 0) : mk ℝ v hv ∈ affineDomain f ↔ f v ≠ 0 := by
  change ¬(ℝ ∙ v) ≤ f.ker ↔ _
  rw [Submodule.span_singleton_le_iff_mem]
  rfl

theorem isOpen_affineDomain : IsOpen (affineDomain f) := by
  change IsOpen ((mk' ℝ) ⁻¹' affineDomain f)
  have he : (mk' ℝ) ⁻¹' affineDomain f = {v : {v : F // v ≠ 0} | f v.val ≠ 0} :=
    Set.ext fun z => mk_mem_affineDomain f z.val z.property
  rw [he]
  exact isOpen_ne_fun (f.continuous.comp continuous_subtype_val) continuous_const

/-- The representative of a transverse line on the affine hyperplane f(v)=1. -/
def affineRepresentative : ℙ ℝ F → F :=
  Projectivization.lift (fun z : {v : F // v ≠ 0} => (f z.val)⁻¹ • z.val) (by
    intro x y c h
    have hc : c ≠ 0 := by
      rintro rfl
      exact x.property (h.trans (zero_smul ℝ y.val))
    rw [h, map_smul, smul_eq_mul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one])

theorem affineRepresentative_mk (v : F) (hv : v ≠ 0) :
    affineRepresentative f (mk ℝ v hv) = (f v)⁻¹ • v := rfl

private theorem eval_affineRepresentative (l : ℙ ℝ F) (hl : l ∈ affineDomain f) :
    f (affineRepresentative f l) = 1 := by
  induction l using Projectivization.ind with
  | h v hv =>
    have h : f v ≠ 0 := (mk_mem_affineDomain f v hv).mp hl
    rw [affineRepresentative_mk, map_smul, smul_eq_mul, inv_mul_cancel₀ h]

theorem continuous_affineRepresentative : Continuous (fun z : affineDomain f =>
    affineRepresentative f z.val) := by
  let q := mk' ℝ (V := F)
  have hq := (isOpenQuotientMap_real_mk' (E := F)).restrictPreimage (affineDomain f)
  apply hq.isQuotientMap.continuous_iff.mpr
  let v (z : q ⁻¹' affineDomain f) := z.val.val
  have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
  have hn (z : q ⁻¹' affineDomain f) : f (v z) ≠ 0 :=
    (mk_mem_affineDomain f z.val.val z.val.property).mp z.property
  exact ((f.continuous.comp hv).inv₀ hn).smul hv

/-- The affine patch is literally the hyperplane f=1, by unique normalized representative.
This homeomorphism uses the quotient topology induced by the original nonzero vectors. -/
def affineHomeomorph : affineDomain f ≃ₜ {v : F // f v = 1} := by
  have hne (v : {v : F // f v = 1}) : v.val ≠ 0 := by
    intro h
    exact zero_ne_one (((map_zero f).symm.trans (congrArg f h.symm)).trans v.property)
  let inv (v : {v : F // f v = 1}) : affineDomain f := ⟨mk ℝ v.val (hne v),
    (mk_mem_affineDomain f _ _).mpr (fun hz => zero_ne_one (hz.symm.trans v.property))⟩
  refine
    { toFun := fun l => ⟨affineRepresentative f l.val, eval_affineRepresentative f l.val l.property⟩
      invFun := inv
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (continuous_affineRepresentative f).subtype_mk _
      continuous_invFun := ?_ }
  · intro l
    apply Subtype.ext
    refine Eq.trans ?_ l.val.mk_rep
    apply (mk_eq_mk_iff' ℝ _ _ _ _).mpr
    refine ⟨(f l.val.rep)⁻¹, ?_⟩
    exact (affineRepresentative_mk f l.val.rep l.val.rep_nonzero).symm.trans
      (congrArg (affineRepresentative f) l.val.mk_rep)
  · intro v
    apply Subtype.ext
    change (f v.val)⁻¹ • v.val = v.val
    rw [v.property, inv_one, one_smul]
  · have hc : Continuous (fun v : {v : F // f v = 1} => (⟨v.val, hne v⟩ : {v : F // v ≠ 0})) :=
      continuous_subtype_val.subtype_mk _
    exact (isOpenQuotientMap_real_mk'.continuous.comp hc).subtype_mk _

end Projectivization
