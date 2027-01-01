import IndexTheory.Index.CurvatureProjectionFredholm
import Mathlib.Tactic.Linter

/-! Exact affine-endpoint kernel comparison on the original max-norm
products. The finite stabilizing map is allowed to be real-linear and
noninjective. This constructs no determinant or quotient orientation. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CurvatureStabilizationKernel
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual affine curvature derivative restricted to the universal kernel. -/
def restricted (B : P →L[ℝ] F) (D : E →L[ℝ] F) (L : P →L[ℝ] Z) :
    (B.coprod D).ker →L[ℝ] Z :=
  (-L.comp (ContinuousLinearMap.fst ℝ P E)).comp (B.coprod D).ker.subtypeL

private theorem coefficient_eq (B : P →L[ℝ] F) (D : E →L[ℝ] F)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (J : W →L[ℝ] Z)
    (x : ((restricted B D L).coprod J).ker) : x.val.1.val.1 = T3 (J x.val.2) := by
  have hx := x.property
  change -L x.val.1.val.1 + J x.val.2 = 0 at hx
  have hp : L x.val.1.val.1 = J x.val.2 := by
    have ht := congrArg (fun z => L x.val.1.val.1 + z) hx
    simpa only [← add_assoc, add_neg_cancel, zero_add, add_zero] using ht.symm
  have ht : T3 (L x.val.1.val.1) = x.val.1.val.1 :=
    congrArg (fun A : P →L[ℝ] P => A x.val.1.val.1) hleft
  exact ht.symm.trans (congrArg T3 hp)

/-- Forget the coefficient determined by the actual curvature equation. -/
def forward (B : P →L[ℝ] F) (D : E →L[ℝ] F)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (J : W →L[ℝ] Z) :
    ((restricted B D L).coprod J).ker →L[ℝ] (D.coprod (B.comp (T3.comp J))).ker where
  toFun x := ⟨(x.val.1.val.2,x.val.2),by
    have hx := x.val.1.property
    change B x.val.1.val.1 + D x.val.1.val.2 = 0 at hx
    change D x.val.1.val.2 + B (T3 (J x.val.2)) = 0
    rw [← coefficient_eq B D L T3 hleft J x, add_comm]
    exact hx⟩
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' r x := by apply Subtype.ext; rfl
  cont := by fun_prop

/-- Restore the original coefficient using the genuine right inverse. -/
def backward (B : P →L[ℝ] F) (D : E →L[ℝ] F)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z) (J : W →L[ℝ] Z) :
    (D.coprod (B.comp (T3.comp J))).ker →L[ℝ] ((restricted B D L).coprod J).ker where
  toFun y := ⟨(⟨(T3 (J y.val.2),y.val.1),by
    have hy := y.property
    change D y.val.1 + B (T3 (J y.val.2)) = 0 at hy
    change B (T3 (J y.val.2)) + D y.val.1 = 0
    rwa [add_comm]⟩,y.val.2),by
    change -L (T3 (J y.val.2)) + J y.val.2 = 0
    have ht : L (T3 (J y.val.2)) = J y.val.2 :=
      congrArg (fun A : Z →L[ℝ] Z => A (J y.val.2)) hright
    rw [ht,neg_add_cancel]⟩
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (T3 (J (x.val.2 + y.val.2)), x.val.1 + y.val.1) =
        (T3 (J x.val.2) + T3 (J y.val.2), x.val.1 + y.val.1)
      simp only [map_add]
    · rfl
  map_smul' r x := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (T3 (J (r • x.val.2)), r • x.val.1) =
        (r • T3 (J x.val.2), r • x.val.1)
      simp only [map_smul]
    · rfl
  cont := by fun_prop

/-- The literal curvature-stabilized tangent kernel is continuously linearly
equivalent to the actual Dirac kernel stabilized by B∘T3∘J. No injectivity,
complex-linearity, or orientation of J is assumed. -/
def kernelEquiv (B : P →L[ℝ] F) (D : E →L[ℝ] F)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (J : W →L[ℝ] Z) :
    ((restricted B D L).coprod J).ker ≃L[ℝ] (D.coprod (B.comp (T3.comp J))).ker where
  toLinearEquiv :=
    { (forward B D L T3 hleft J).toLinearMap with
      invFun := backward B D L T3 hright J
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext
          · exact (coefficient_eq B D L T3 hleft J x).symm
          · rfl
        · rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
  continuous_toFun := (forward B D L T3 hleft J).continuous
  continuous_invFun := (backward B D L T3 hright J).continuous

/-- The stabilizing coordinate is literally unchanged. -/
theorem kernelEquiv_stabilizer (B : P →L[ℝ] F) (D : E →L[ℝ] F)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (J : W →L[ℝ] Z)
    (x : ((restricted B D L).coprod J).ker) :
    (kernelEquiv B D L T3 hright hleft J x).val.2 = x.val.2 := rfl

/-- Surjectivity of the actual universal derivative and the affine curvature
stabilization gives a genuine stabilization of the same Dirac operator.
The sign follows the actual affine derivative -L∘fst. -/
theorem surjective_dirac_stabilization (B : P →L[ℝ] F) (D : E →L[ℝ] F)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (J : W →L[ℝ] Z)
    (hU : Function.Surjective (B.coprod D))
    (hA : Function.Surjective ((restricted B D L).coprod J)) :
    Function.Surjective (D.coprod (B.comp (T3.comp J))) := by
  intro y
  obtain ⟨⟨p,v⟩,hy⟩ := hU y
  obtain ⟨⟨k,w⟩,hk⟩ := hA (L p)
  change B p + D v = y at hy
  change -L k.val.1 + J w = L p at hk
  have hw : J w = L (p + k.val.1) := by
    calc
      J w = L k.val.1 + (-L k.val.1 + J w) := by abel
      _ = L k.val.1 + L p := congrArg (fun z => L k.val.1 + z) hk
      _ = L (p + k.val.1) := by rw [map_add, add_comm]
  have hp : T3 (J w) = p + k.val.1 := by
    rw [hw]
    exact congrArg (fun A : P →L[ℝ] P => A (p + k.val.1)) hleft
  have hker := k.property
  change B k.val.1 + D k.val.2 = 0 at hker
  refine ⟨(v + k.val.2,w),?_⟩
  change D (v + k.val.2) + B (T3 (J w)) = y
  rw [hp,map_add,map_add]
  calc
    D v + D k.val.2 + (B p + B k.val.1) =
      (B p + D v) + (B k.val.1 + D k.val.2) := by abel
    _ = y := by rw [hy,hker,add_zero]

/-- Derive the bounded coefficient term from the ACTUAL universal derivative
and its original formula, then compare the literal restricted fderiv kernel.
No unrelated model tangent carrier is substituted. -/
theorem of_derivatives
    (G : P × E → F) (f₂ : P × E → Z) (x : P × E)
    (U : P × E →L[ℝ] F) (D : E →L[ℝ] F) (b : P → F)
    (hformula : ∀ p v, U (p,v) = D v + b p)
    (hG : HasFDerivAt G U x) (L : P →L[ℝ] Z)
    (hf : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (J : W →L[ℝ] Z) :
    ∃ B : P →L[ℝ] F, (∀ p, B p = b p) ∧
      (∃ e : ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod J).ker
          ≃L[ℝ] (D.coprod (B.comp (T3.comp J))).ker,
        (∀ k, (e k).val = (k.val.1.val.2,k.val.2)) ∧
        (∀ y, (e.symm y).val.1.val.1 = T3 (J y.val.2))) ∧
      (Function.Surjective U →
        Function.Surjective ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod J) →
        Function.Surjective (D.coprod (B.comp (T3.comp J)))) := by
  let B : P →L[ℝ] F := U.comp (ContinuousLinearMap.inl ℝ P E)
  have hb (p : P) : B p = b p := by
    change U (p,0) = b p
    have h := hformula p 0
    simpa only [map_zero,zero_add] using h
  have hU : U = B.coprod D := by
    apply ContinuousLinearMap.ext
    intro z
    change U (z.1,z.2) = B z.1 + D z.2
    rw [hformula,hb,add_comm]
  have hfd : fderiv ℝ G x = B.coprod D := hG.fderiv.trans hU
  refine ⟨B,hb,?_,?_⟩
  · rw [LevelSetFredholmCriticalValues.restrictedDerivative,hf.fderiv,hfd]
    exact ⟨kernelEquiv B D L T3 hright hleft J,fun _ => rfl,fun _ => rfl⟩
  · intro hs ht
    rw [hU] at hs
    rw [LevelSetFredholmCriticalValues.restrictedDerivative,hf.fderiv,hfd] at ht
    exact surjective_dirac_stabilization B D L T3 hleft J hs ht

/-- Extract the actual bounded real Dirac component from the original
universal derivative while retaining pointwise equality with the given
original Dirac function. This avoids changing any stored real normed-space
dictionary in the geometric specialization. -/
theorem of_function_derivative
    (G : P × E → F) (f₂ : P × E → Z) (x : P × E)
    (U : P × E →L[ℝ] F) (d : E → F) (hd₀ : d 0 = 0) (b : P → F)
    (hformula : ∀ p v, U (p,v) = d v + b p)
    (hG : HasFDerivAt G U x) (L : P →L[ℝ] Z)
    (hf : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (J : W →L[ℝ] Z) :
    ∃ D : E →L[ℝ] F, (∀ v, D v = d v) ∧
      ∃ B : P →L[ℝ] F, (∀ p, B p = b p) ∧
        (∃ e : ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod J).ker
            ≃L[ℝ] (D.coprod (B.comp (T3.comp J))).ker,
          (∀ k, (e k).val = (k.val.1.val.2,k.val.2)) ∧
          (∀ y, (e.symm y).val.1.val.1 = T3 (J y.val.2))) ∧
        (Function.Surjective U →
          Function.Surjective ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod J) →
          Function.Surjective (D.coprod (B.comp (T3.comp J)))) := by
  let D : E →L[ℝ] F := U.comp (ContinuousLinearMap.inr ℝ P E)
  have hb₀ : b 0 = 0 := by
    have h := hformula 0 0
    simpa only [← Prod.zero_eq_mk,map_zero,hd₀,zero_add] using h.symm
  have hd (v : E) : D v = d v := by
    change U (0,v) = d v
    simpa only [hb₀,add_zero] using hformula 0 v
  refine ⟨D,hd,?_⟩
  exact of_derivatives G f₂ x U D b (fun p v => (hformula p v).trans (by rw [hd]))
    hG L hf T3 hright hleft J

end IndexTheory.Index.CurvatureStabilizationKernel
#lint- only unusedArguments simpNF synTaut
