import IndexTheory.Index.RetainedRadiusLocalization
import IndexTheory.Index.OrbitExcisionFrontier

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedFrontierOrbit
open Set Metric Topology
open RetainedRadiusLocalization
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ)

/-- The ENTIRE original zero-set frontier, regarded inside the SAME retained
ambient set. The topology used in frontier is the original zero-set subtype. -/
def frontierSet : Set (retainedSet f P δ r) :=
  {x | (⟨x.val,x.property.1⟩ : {y : A × E // f y=0}) ∈
    frontier (LocalGraphExcision.exterior f P δ r)}

/-- Its image under the actual retained orbit quotient projection. -/
def frontierImage (act : MulAction Circle (retainedSet f P δ r)) :
    Set (UniversalCircleQuotient4.orbitQuotient act) :=
  @Quotient.mk _ (@MulAction.orbitRel Circle _ _ act) '' frontierSet f P δ r

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] in
/-- The entire original frontier is invariant under the SAME physical action.
This is derived from the open quotient/frontier theorem on the actual zero
set and the original maximum-norm and radius invariances. -/
theorem frontierSet_invariant
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (act : MulAction Circle (retainedSet f P δ r))
    (ha : ∀ (z : Circle) (x : retainedSet f P δ r),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val) :
    ∀ (z : Circle) x, @SMul.smul Circle _ act.toSMul z x ∈ frontierSet f P δ r ↔
      x ∈ frontierSet f P δ r := by
  let a0 := RetainedPhysicalQuotient.physicalAction {x | f x=0} (0:E) hf
  let : MulAction Circle {x : A × E // f x=0} := a0
  let : ContinuousSMul Circle {x : A × E // f x=0} :=
    RetainedPhysicalQuotient.continuous_actual_action _ (0:E) a0 (fun _ _ => rfl)
  have hW : ∀ (z : Circle) (x : {y : A × E // f y=0}),
      z • x ∈ LocalGraphExcision.exterior f P δ r ↔ x ∈ LocalGraphExcision.exterior f P δ r := by
    intro z x
    change ¬(UniversalCircle4.shiftCircle (0:E) z x.val ∈ ball 0 δ ∧
      ‖P (UniversalCircle4.shiftCircle (0:E) z x.val)‖<r) ↔
      ¬(x.val ∈ ball 0 δ ∧ ‖P x.val‖<r)
    simp only [mem_ball_zero_iff,norm_shift_zero,hP]
  have hb := OrbitExcisionFrontier.frontier_invariant (LocalGraphExcision.exterior f P δ r) hW
  intro z x
  have he : (⟨(@SMul.smul Circle _ act.toSMul z x).val,
      (@SMul.smul Circle _ act.toSMul z x).property.1⟩ : {y : A × E // f y=0})=
      z • (⟨x.val,x.property.1⟩ : {y : A × E // f y=0}) := Subtype.ext (ha z x)
  change _ ∈ frontier (LocalGraphExcision.exterior f P δ r) ↔ _
  rw [he]
  exact hb z ⟨x.val,x.property.1⟩

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] in
/-- Membership in the quotient image of the ENTIRE frontier is exactly
frontier membership of any actual retained representative. -/
theorem mem_frontierImage_iff
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (act : MulAction Circle (retainedSet f P δ r))
    (ha : ∀ (z : Circle) (x : retainedSet f P δ r),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (x : retainedSet f P δ r) :
    @Quotient.mk _ (@MulAction.orbitRel Circle _ _ act) x ∈ frontierImage f P δ r act ↔
      (⟨x.val,x.property.1⟩ : {y : A × E // f y=0}) ∈
        frontier (LocalGraphExcision.exterior f P δ r) := by
  let := act
  have h := OrbitExcisionFrontier.preimage_image_invariant (frontierSet f P δ r)
    (frontierSet_invariant f P δ r hf hP act ha)
  change x ∈ (Quotient.mk (MulAction.orbitRel Circle _) ⁻¹'
    (Quotient.mk (MulAction.orbitRel Circle _) '' frontierSet f P δ r)) ↔ x ∈ frontierSet f P δ r
  rw [h]

end IndexTheory.Index.RetainedFrontierOrbit
#lint- only unusedArguments simpNF synTaut
