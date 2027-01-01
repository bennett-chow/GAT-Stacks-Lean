import IndexTheory.Index.SameRetainedOriginalImage
import IndexTheory.Index.PhysicalPrincipalBundle
import IndexTheory.Index.PhysicalLinePhaseComparison
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalRetainedLineRepresentatives
open Set Topology Bundle OrbitPrincipalFiber
open OriginalProductCircleAction ReducibleEquationRecenter RecenterSolutionQuotient
open RetainedPhysicalQuotient RetainedRadiusLocalization
variable {P E F Z K : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [NormedSpace ℝ Z] in
/-- The exact two quotient homeomorphisms on the SAME retained region have
actual representatives related by affine recentering and the SAME physical
spinor. This identifies the native chart line with the original physical line. -/
theorem same_physical_representatives
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (projK : (P × E) →L[ℝ] K) (δ r : ℝ)
    (hf : ∀ (z : Circle) x, equation G f1 p u η (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔
      equation G f1 p u η x=0)
    (hprojK : ∀ (z : Circle) x, ‖projK (UniversalCircle4.shiftCircle (0:E) z x)‖=‖projK x‖) :
    let f := equation G f1 p u η
    let S := retainedSet f projK δ r
    let act := physicalAction S (0:E) (retainedSet_invariant f projK δ r hf hprojK)
    let a₀ := originalSolutionAction G f1 u η hs
    let T := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior f projK δ r
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a₀) '' T
    ∀ hT : ∀ (z : Circle) x, @SMul.smul Circle _ a₀.toSMul z x ∈ T ↔ x ∈ T,
    let hS := ambientRetained_invariant _ u hs a₀ (fun _ _ => rfl) T hT
    let a := physicalAction (ambientRetained T) u hS
    ∀ eR : UniversalCircleQuotient4.orbitQuotient act ≃ₜ I,
    (∀ x : S, (eR (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x)).val=
      @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a₀)
        (solutionHomeomorph G f1 p u η ⟨x.val,x.property.1⟩)) →
    ∀ eO : UniversalCircleQuotient4.orbitQuotient a ≃ₜ I,
    (∀ z : ambientRetained T, (eO (@Quotient.mk _ (@MulAction.orbitRel Circle _ _ a) z)).val=
      @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a₀) (retainedInclusion T z)) →
    ∀ y : I, ∃ x : S, ∃ z : ambientRetained T,
      eR.symm y=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x ∧
      eO.symm y=@Quotient.mk _ (@MulAction.orbitRel Circle _ _ a) z ∧
      (0:E)+x.val.2=u+z.val.2 := by
  dsimp only
  intro hT eR hR eO hO y
  let x := (eR.symm y).out
  let z₀ := solutionHomeomorph G f1 p u η ⟨x.val,x.property.1⟩
  let z : ambientRetained (solutionHomeomorph G f1 p u η ''
      LocalGraphExcision.exterior (equation G f1 p u η) projK δ r) :=
    ⟨z₀.val,⟨z₀,⟨⟨x.val,x.property.1⟩,x.property.2,rfl⟩,rfl⟩⟩
  have hx : eR (Quotient.mk _ x)=y := by
    rw [Quotient.out_eq]
    exact eR.apply_symm_apply y
  have hz : eO (Quotient.mk _ z)=y := by
    apply Subtype.ext
    rw [hO,← hx,hR]
    rfl
  refine ⟨x,z,(Quotient.out_eq _).symm,?_,?_⟩
  · exact (congrArg eO.symm hz).symm.trans (eO.symm_apply_apply _)
  · change (0:E)+x.val.2=u+(x.val.2-u)
    abel
end IndexTheory.Index.OriginalRetainedLineRepresentatives
#lint- only unusedArguments simpNF synTaut
