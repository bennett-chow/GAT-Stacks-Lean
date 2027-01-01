import IndexTheory.Index.RegularFiberQuotientChart
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.QuotientPhaseRegion
open Set Topology CirclePhaseSlice PhysicalPhaseTransition
variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem functional_shift_ne_zero_iff (u : E) (ℓ : E →L[ℂ] ℂ)
    (z : Circle) (x : P × E) :
    ℓ (u+(UniversalCircle4.shiftCircle u z x).2)≠0 ↔ ℓ (u+x.2)≠0 := by
  change ℓ (u+((z : ℂ) • (u+x.2)-u))≠0 ↔ _
  have hh : u+((z : ℂ) • (u+x.2)-u)=(z : ℂ) • (u+x.2) := by abel
  rw [hh]
  exact chartSet_circle ℓ z (u+x.2)

/-- Membership in the actual quotient image of a positive phase patch is
equivalent to the exact normalization-domain condition on any representative. -/
theorem quotient_mem_positive_region_iff (S U : Set (P × E)) (u : E)
    (ℓ : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (x : S) :
    @Quotient.mk S (@MulAction.orbitRel Circle S _ act) x ∈
      @Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
        {y : S | y.val ∈ U ∧ u+y.val.2 ∈ sliceSet ℓ} ↔
      ℓ (u+x.val.2)≠0 ∧ normalize u ℓ x.val ∈ U := by
  let := act
  constructor
  · rintro ⟨y,⟨hyU,hypos⟩,he⟩
    obtain ⟨z,hz⟩ := Quotient.exact he
    have hxy : UniversalCircle4.shiftCircle u z x.val=y.val :=
      (ha z x).symm.trans (congrArg Subtype.val hz)
    have hdet : ℓ (u+y.val.2)≠0 := sliceSet_subset_chartSet ℓ hypos
    have hdetx : ℓ (u+x.val.2)≠0 := by
      apply (functional_shift_ne_zero_iff u ℓ z x.val).mp
      simpa only [hxy] using hdet
    have hn : normalize u ℓ x.val=y.val := by
      rw [← normalize_shift u ℓ z x.val,hxy,normalize_eq_self u ℓ hypos]
    exact ⟨hdetx,hn ▸ hyU⟩
  · rintro ⟨hdet,hU⟩
    let y : S := ⟨normalize u ℓ x.val,(normalize_mem S u ℓ hS hdet).mpr x.property⟩
    have hp : u+y.val.2 ∈ sliceSet ℓ := by
      change u+(normalizeScalar ℓ (u+x.val.2)-u) ∈ sliceSet ℓ
      have hh : u+(normalizeScalar ℓ (u+x.val.2)-u)=normalizeScalar ℓ (u+x.val.2) := by abel
      rw [hh]
      exact normalizeScalar_mem_sliceSet ℓ hdet
    refine ⟨y,⟨hU,hp⟩,Quotient.sound ?_⟩
    refine ⟨(phase ⟨ℓ (u+x.val.2),hdet⟩)⁻¹,?_⟩
    apply Subtype.ext
    exact (ha _ x).trans (normalize_eq_shift u ℓ hdet).symm

end IndexTheory.Index.QuotientPhaseRegion
#lint- only unusedArguments simpNF synTaut
