import IndexTheory.Index.PhaseKernelStabilization
import IndexTheory.Index.JoinedCurvatureKernelFamily
import IndexTheory.Index.CompactCircleQuotientProper
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.JoinedKernelCircleAction
open Set Topology
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The literal whole joined homotopy-kernel total space over the original
regular locus and real time, with its inherited original topology. -/
abbrev Total (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E) (W : Submodule ℝ Z) :=
  StabilizedKernelAtlas.ActualTotal
    (fun xt : {x : P × E | u+x.2≠0 ∧ G x=0} × ℝ =>
      JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2))

theorem shiftLinear_apply (z : Circle) (x : P × E) :
    PhaseKernelStabilization.shiftLinear (P := P) z x = (x.1,(z : ℂ) • x.2) := rfl

theorem shiftLinear_one (x : P × E) :
    PhaseKernelStabilization.shiftLinear (P := P) 1 x = x := by
  rw [shiftLinear_apply]
  simp

theorem shiftLinear_mul (z t : Circle) (x : P × E) :
    PhaseKernelStabilization.shiftLinear (P := P) (z*t) x =
      PhaseKernelStabilization.shiftLinear (P := P) z
        (PhaseKernelStabilization.shiftLinear (P := P) t x) := by
  simp only [shiftLinear_apply,Circle.coe_mul,smul_smul]

/-- Actual action on every vector of the WHOLE joined-kernel family.
Kernel preservation is deduced from the produced actual kernel intertwining. -/
def phaseAction (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (W : Submodule ℝ Z) (z : Circle) (q : Total G f₁ f₂ u W) : Total G f₁ f₂ u W := by
  refine ⟨((@SMul.smul _ _ a.toSMul z q.val.1.1,q.val.1.2),
    (PhaseKernelStabilization.shiftLinear (P := P) z q.val.2.1,q.val.2.2)),?_⟩
  obtain ⟨e,he,ht,_⟩ := hp z q.val.1.1.val
  have hg := congrArg Prod.fst q.property
  have hf := congrArg Prod.snd q.property
  change (fderiv ℝ G q.val.1.1.val) q.val.2.1 = 0 at hg
  change (JoinedCurvatureKernelFamily.ambient f₁ f₂ q.val.1.1.val q.val.1.2) q.val.2.1 +
    (q.val.2.2 : Z) = 0 at hf
  let k : (fderiv ℝ G q.val.1.1.val).ker := ⟨q.val.2.1,hg⟩
  apply Prod.ext
  · change (fderiv ℝ G (@SMul.smul _ _ a.toSMul z q.val.1.1).val)
      (PhaseKernelStabilization.shiftLinear (P := P) z q.val.2.1) = 0
    rw [ha]
    have hk : (fderiv ℝ G (UniversalCircle4.shiftCircle u z q.val.1.1.val)) (e k).val = 0 :=
      (e k).property
    rwa [he] at hk
  · change (JoinedCurvatureKernelFamily.ambient f₁ f₂
      (@SMul.smul _ _ a.toSMul z q.val.1.1).val q.val.1.2)
        (PhaseKernelStabilization.shiftLinear (P := P) z q.val.2.1) + (q.val.2.2 : Z) = 0
    rw [ha]
    have hc := congrArg (fun T : (fderiv ℝ G q.val.1.1.val).ker →L[ℝ] Z => T k) (ht q.val.1.2)
    change (JoinedCurvatureKernelFamily.ambient f₁ f₂
      (UniversalCircle4.shiftCircle u z q.val.1.1.val) q.val.1.2) (e k).val =
        (JoinedCurvatureKernelFamily.ambient f₁ f₂ q.val.1.1.val q.val.1.2) q.val.2.1 at hc
    rw [he] at hc
    rw [hc]
    exact hf

/-- Each actual phase action is also a genuine bounded linear equivalence
between the corresponding original joined kernels. -/
def fiberEquiv (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (W : Submodule ℝ Z) (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}) (t : ℝ) :
    (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x.val,t)).ker ≃L[ℝ]
      (JoinedCurvatureKernelFamily.family G f₁ f₂ W ((@SMul.smul _ _ a.toSMul z x).val,t)).ker := by
  let := a
  let A := fun y : {x : P × E | u+x.2≠0 ∧ G x=0} =>
    JoinedCurvatureKernelFamily.family G f₁ f₂ W (y.val,t)
  let forward : (A x).ker →L[ℝ] (A (z • x)).ker :=
    ((((PhaseKernelStabilization.shiftLinear (P := P) z).prodCongr
      (ContinuousLinearEquiv.refl ℝ W)).toContinuousLinearMap).comp (A x).ker.subtypeL).codRestrict
      (A (z • x)).ker (by
        intro v
        exact (phaseAction G f₁ f₂ u hp a ha W z ⟨((x,t),v.val),v.property⟩).property)
  let backward : (A (z • x)).ker →L[ℝ] (A x).ker :=
    ((((PhaseKernelStabilization.shiftLinear (P := P) z⁻¹).prodCongr
      (ContinuousLinearEquiv.refl ℝ W)).toContinuousLinearMap).comp (A (z • x)).ker.subtypeL).codRestrict
      (A x).ker (by
        intro v
        have h := (phaseAction G f₁ f₂ u hp a ha W z⁻¹ ⟨((z • x,t),v.val),v.property⟩).property
        change (JoinedCurvatureKernelFamily.family G f₁ f₂ W ((z⁻¹ • (z • x)).val,t))
          (PhaseKernelStabilization.shiftLinear (P := P) z⁻¹ v.val.1,v.val.2) = 0 at h
        rw [inv_smul_smul] at h
        exact h)
  exact ContinuousLinearEquiv.equivOfInverse forward backward
    (by
      intro v
      apply Subtype.ext
      apply Prod.ext
      · change PhaseKernelStabilization.shiftLinear (P := P) z⁻¹
          (PhaseKernelStabilization.shiftLinear (P := P) z v.val.1) = v.val.1
        rw [← shiftLinear_mul]
        simp [shiftLinear_one]
      · rfl)
    (by
      intro v
      apply Subtype.ext
      apply Prod.ext
      · change PhaseKernelStabilization.shiftLinear (P := P) z
          (PhaseKernelStabilization.shiftLinear (P := P) z⁻¹ v.val.1) = v.val.1
        rw [← shiftLinear_mul]
        simp [shiftLinear_one]
      · rfl)

theorem fiberEquiv_apply (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (W : Submodule ℝ Z) (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}) (t : ℝ)
    (v : (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x.val,t)).ker) :
    (fiberEquiv G f₁ f₂ u hp a ha W z x t v).val =
      (PhaseKernelStabilization.shiftLinear (P := P) z v.val.1,v.val.2) := rfl

/-- The original group laws hold on the WHOLE actual kernel total space. -/
@[instance_reducible] def action (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (W : Submodule ℝ Z) : MulAction Circle (Total G f₁ f₂ u W) := by
  let := a
  exact {
    smul := phaseAction G f₁ f₂ u hp a ha W
    one_smul := by
      intro q
      apply Subtype.ext
      change (((1 : Circle) • q.val.1.1,q.val.1.2),
        (PhaseKernelStabilization.shiftLinear (P := P) 1 q.val.2.1,q.val.2.2)) = q.val
      rw [one_smul,shiftLinear_one]
    mul_smul := by
      intro z t q
      apply Subtype.ext
      change (((z*t) • q.val.1.1,q.val.1.2),
        (PhaseKernelStabilization.shiftLinear (P := P) (z*t) q.val.2.1,q.val.2.2)) =
          ((z • (t • q.val.1.1),q.val.1.2),
            (PhaseKernelStabilization.shiftLinear (P := P) z
              (PhaseKernelStabilization.shiftLinear (P := P) t q.val.2.1),q.val.2.2))
      rw [mul_smul,shiftLinear_mul] }

/-- Joint continuity follows from the actual continuous base action and
the literal complex phase formula on the original spinor coordinate. -/
theorem continuous_action (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (hcont : @ContinuousSMul Circle {x : P × E | u+x.2≠0 ∧ G x=0}
      a.toSMul inferInstance inferInstance)
    (W : Submodule ℝ Z) :
    @ContinuousSMul Circle (Total G f₁ f₂ u W) (action G f₁ f₂ u hp a ha W).toSMul
      inferInstance inferInstance := by
  let := a
  let := hcont
  let := action G f₁ f₂ u hp a ha W
  refine ⟨?_⟩
  change Continuous (fun p : Circle × Total G f₁ f₂ u W =>
    phaseAction G f₁ f₂ u hp a ha W p.1 p.2)
  unfold phaseAction
  apply Continuous.subtype_mk
  change Continuous (fun p : Circle × Total G f₁ f₂ u W =>
    ((p.1 • p.2.val.1.1,p.2.val.1.2),
      ((p.2.val.2.1.1,(p.1 : ℂ) • p.2.val.2.1.2),p.2.val.2.2)))
  fun_prop

/-- A genuine continuous original Circle action on the whole joined family;
exact base, time, source-phase and W formulas are retained. The actual base
orbit quotient is fixed, so selected quotient preimages are invariant.
Transparent exact whole-action contract on original carriers. -/
def Package (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0}) : Prop :=
    letI := a
    ∀ W : Submodule ℝ Z, ∃ b : MulAction Circle (Total G f₁ f₂ u W),
      @ContinuousSMul Circle (Total G f₁ f₂ u W) b.toSMul inferInstance inferInstance ∧
      (∀ z q, (@SMul.smul _ _ b.toSMul z q).val.1 = (z • q.val.1.1,q.val.1.2)) ∧
      (∀ z q, (@SMul.smul _ _ b.toSMul z q).val.2.1 =
        PhaseKernelStabilization.shiftLinear (P := P) z q.val.2.1) ∧
      (∀ z q, (@SMul.smul _ _ b.toSMul z q).val.2.2 = q.val.2.2) ∧
      (∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}) (t : ℝ),
        ∃ e : (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x.val,t)).ker ≃L[ℝ]
          (JoinedCurvatureKernelFamily.family G f₁ f₂ W ((z • x).val,t)).ker,
          ∀ v, (e v).val = (PhaseKernelStabilization.shiftLinear (P := P) z v.val.1,v.val.2)) ∧
      ∀ z q, Quotient.mk (MulAction.orbitRel Circle {x : P × E | u+x.2≠0 ∧ G x=0})
        (@SMul.smul _ _ b.toSMul z q).val.1.1 = Quotient.mk _ q.val.1.1

theorem of_package (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (hcont : @ContinuousSMul Circle {x : P × E | u+x.2≠0 ∧ G x=0}
      a.toSMul inferInstance inferInstance) :
    Package G f₁ f₂ u a := by
  let := a
  intro W
  refine ⟨action G f₁ f₂ u hp a ha W,continuous_action G f₁ f₂ u hp a ha hcont W,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    (fun z x t => ⟨fiberEquiv G f₁ f₂ u hp a ha W z x t,
      fiberEquiv_apply G f₁ f₂ u hp a ha W z x t⟩),?_⟩
  intro z q
  apply Quotient.sound
  exact ⟨z,rfl⟩
end IndexTheory.Index.JoinedKernelCircleAction
#lint- only unusedArguments simpNF synTaut
