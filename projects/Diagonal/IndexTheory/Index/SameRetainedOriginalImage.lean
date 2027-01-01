import IndexTheory.Index.RecenteredRetainedQuotient
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SameRetainedOriginalImage
open Set Topology
open RecenterSolutionQuotient ReducibleEquationRecenter RetainedRadiusLocalization
open RetainedPhysicalQuotient RecenteredRetainedQuotient
variable {P E F Z K : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedAddCommGroup Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [IsScalarTower ℝ ℂ E] in
/-- Exact image identification for the SAME graph projection, recovery buffer
and excision radius. The original quotient has its literal subtype topology. -/
theorem exists_same_retained_homeomorph
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (π : (P × E) →L[ℝ] K) (δ r : ℝ)
    (hf : ∀ (z : Circle) x, equation G f1 p u η (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔
      equation G f1 p u η x=0)
    (hπ : ∀ (z : Circle) x, ‖π (UniversalCircle4.shiftCircle (0:E) z x)‖=‖π x‖)
    (hc : IsCompact (LocalGraphExcision.exterior (equation G f1 p u η) π δ r)) :
    let f := equation G f1 p u η
    let S := retainedSet f π δ r
    let a0 := physicalAction S (0:E) (retainedSet_invariant f π δ r hf hπ)
    let a1 := originalSolutionAction G f1 u η hs
    let T := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior f π δ r
    ∃ e : UniversalCircleQuotient4.orbitQuotient a0 ≃ₜ
      (@Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1) '' T),
      ∀ x : S,
        (e (@Quotient.mk S (@MulAction.orbitRel Circle S _ a0) x)).val=
          @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1)
            (solutionHomeomorph G f1 p u η ⟨x.val,x.property.1⟩) := by
  have hcS : IsCompact (retainedSet (equation G f1 p u η) π δ r) := by
    rw [retainedSet_eq_image_exterior]
    exact hc.image continuous_subtype_val
  have he : {x : {x : P × E // equation G f1 p u η x=0} |
      x.val ∈ retainedSet (equation G f1 p u η) π δ r}=
      LocalGraphExcision.exterior (equation G f1 p u η) π δ r := by
    ext x
    change (equation G f1 p u η x.val=0 ∧ _) ↔ _
    exact and_iff_right x.property
  obtain ⟨e,heq⟩ := exists_original_image_homeomorph G f1 p u η hs
    (retainedSet (equation G f1 p u η) π δ r) (fun _ hx => hx.1)
    (retainedSet_invariant (equation G f1 p u η) π δ r hf hπ) hcS
  refine ⟨e.trans (Homeomorph.setCongr (by rw [he])),?_⟩
  exact heq
end IndexTheory.Index.SameRetainedOriginalImage
#lint- only unusedArguments simpNF synTaut
