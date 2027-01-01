import IndexTheory.Index.CurvatureCoefficient
import IndexTheory.Index.StableKernelFamilyComparison
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.ActualAffineKernelFamily
open scoped ContDiff
section LiteralKernel
variable {X F Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Both genuine original equations on the original max-norm product.
The kernel is a literal ambient subspace, before the fixed extra factor. -/
def joined (A : X →L[ℝ] F) (Q : X →L[ℝ] Z) (W : Submodule ℝ Z) : X × W →L[ℝ] F × Z :=
  (A.comp (ContinuousLinearMap.fst ℝ X W)).prod (Q.coprod W.subtypeL)

private def flatten (A : X →L[ℝ] F) (Q : X →L[ℝ] Z) (W : Submodule ℝ Z) :
    (((Q.comp A.ker.subtypeL).coprod W.subtypeL).ker) →L[ℝ] (joined A Q W).ker :=
  (((A.ker.subtypeL.comp (ContinuousLinearMap.fst ℝ A.ker W)).prod
    (ContinuousLinearMap.snd ℝ A.ker W)).comp
      ((Q.comp A.ker.subtypeL).coprod W.subtypeL).ker.subtypeL).codRestrict
    (joined A Q W).ker (by
      intro k
      apply Prod.ext
      · exact k.val.1.property
      · exact k.property)

private def unflatten (A : X →L[ℝ] F) (Q : X →L[ℝ] Z) (W : Submodule ℝ Z) :
    (joined A Q W).ker →L[ℝ] (((Q.comp A.ker.subtypeL).coprod W.subtypeL).ker) :=
  ((((ContinuousLinearMap.fst ℝ X W).comp (joined A Q W).ker.subtypeL).codRestrict A.ker
      (by intro k; exact congrArg Prod.fst k.property)).prod
    ((ContinuousLinearMap.snd ℝ X W).comp (joined A Q W).ker.subtypeL)).codRestrict
      ((Q.comp A.ker.subtypeL).coprod W.subtypeL).ker
      (by intro k; exact congrArg Prod.snd k.property)

/-- The literal simultaneous-equation kernel is continuously linearly
identical to the original nested restricted-derivative augmented kernel.
No carrier is replaced merely on a dimension or topology assertion. -/
def fiberEquiv (A : X →L[ℝ] F) (Q : X →L[ℝ] Z) (W : Submodule ℝ Z) :
    (((Q.comp A.ker.subtypeL).coprod W.subtypeL).ker) ≃L[ℝ] (joined A Q W).ker :=
  ContinuousLinearEquiv.equivOfInverse (flatten A Q W) (unflatten A Q W)
    (by intro k; apply Subtype.ext; apply Prod.ext <;> rfl)
    (by intro k; apply Subtype.ext; rfl)

theorem fiberEquiv_apply (A : X →L[ℝ] F) (Q : X →L[ℝ] Z) (W : Submodule ℝ Z)
    (k : (((Q.comp A.ker.subtypeL).coprod W.subtypeL).ker)) :
    (fiberEquiv A Q W k).val = (k.val.1.val,k.val.2) := rfl
end LiteralKernel

section Affine
variable {B P E F Z V : Type*} [TopologicalSpace B]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V]

private theorem derivative_decomposition (G : P × E → F) (x : P × E) (D : E →L[ℂ] F)
    (hreal : (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ)
    (p : P) (v : E) :
    (fderiv ℝ G x) (p,v) = D v + CurvatureCoefficient.coefficient G x p := by
  have hv : (fderiv ℝ G x) (0,v) = D v := congrArg (fun T : E →L[ℝ] F => T v) hreal
  rw [show (p,v) = (0,v)+(p,0) by simp, map_add,hv]
  rfl

private theorem parameter_eq (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (p : P) (z : Z) (h : -L p + z = 0) : p = T3 z := by
  have hh : L p = z := neg_injective (eq_neg_of_add_eq_zero_left h)
  have hi : T3 (L p) = p := congrArg (fun A : P →L[ℝ] P => A p) hl
  exact hi.symm.trans (congrArg T3 hh)

/-- Whole family endpoint identification on the inherited original ambient
topology. The formula is independent of arbitrary kernel frames. The same
original W and additional V coordinates are fixed pointwise by this map. -/
def totalHomeomorph
    (G : P × E → F) (f₂ : P × E → Z) (i : B → P × E) (D : B → E →L[ℂ] F)
    (hreal : ∀ b, (fderiv ℝ G (i b)).comp (ContinuousLinearMap.inr ℝ P E) =
      (D b).restrictScalars ℝ)
    (L : P →L[ℝ] Z)
    (hsecond : ∀ b, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) (i b))
    (T3 : Z →L[ℝ] P) (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P) (W : Submodule ℝ Z) :
    StabilizationTransition.SplitTotal (V := V)
      (fun b => joined (fderiv ℝ G (i b)) (fderiv ℝ f₂ (i b)) W) ≃ₜ
    StabilizationTransition.SplitTotal (V := V)
      (fun b => ((D b).restrictScalars ℝ).coprod (CurvatureCoefficient.coupling G T3 W (i b))) where
  toFun z := ⟨(z.val.1,((z.val.2.1.1.2,z.val.2.1.2),z.val.2.2)),by
    have hg := congrArg Prod.fst z.property
    have hf := congrArg Prod.snd z.property
    change (fderiv ℝ G (i z.val.1)) z.val.2.1.1 = 0 at hg
    change (fderiv ℝ f₂ (i z.val.1)) z.val.2.1.1 + (z.val.2.1.2 : Z) = 0 at hf
    rw [(hsecond z.val.1).fderiv] at hf
    have hp := parameter_eq L T3 hl z.val.2.1.1.1 (z.val.2.1.2 : Z) hf
    rw [derivative_decomposition G (i z.val.1) (D z.val.1) (hreal z.val.1)] at hg
    change D z.val.1 z.val.2.1.1.2 + CurvatureCoefficient.coefficient G (i z.val.1)
      (T3 (z.val.2.1.2 : Z)) = 0
    rwa [hp] at hg⟩
  invFun z := ⟨(z.val.1,(((T3 (z.val.2.1.2 : Z),z.val.2.1.1),z.val.2.1.2),z.val.2.2)),by
    apply Prod.ext
    · change (fderiv ℝ G (i z.val.1)) (T3 (z.val.2.1.2 : Z),z.val.2.1.1) = 0
      rw [derivative_decomposition G (i z.val.1) (D z.val.1) (hreal z.val.1)]
      exact z.property
    · change (fderiv ℝ f₂ (i z.val.1)) (T3 (z.val.2.1.2 : Z),z.val.2.1.1) +
        (z.val.2.1.2 : Z) = 0
      rw [(hsecond z.val.1).fderiv]
      change -L (T3 (z.val.2.1.2 : Z)) + (z.val.2.1.2 : Z) = 0
      rw [show L (T3 (z.val.2.1.2 : Z)) = (z.val.2.1.2 : Z) from
        congrArg (fun A : Z →L[ℝ] Z => A (z.val.2.1.2 : Z)) hr,neg_add_cancel]⟩
  left_inv z := by
    have hf := congrArg Prod.snd z.property
    change (fderiv ℝ f₂ (i z.val.1)) z.val.2.1.1 + (z.val.2.1.2 : Z) = 0 at hf
    rw [(hsecond z.val.1).fderiv] at hf
    have hp := parameter_eq L T3 hl z.val.2.1.1.1 (z.val.2.1.2 : Z) hf
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Prod.ext
        · exact Prod.ext hp.symm rfl
        · rfl
      · rfl
  right_inv z := Subtype.ext rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem totalHomeomorph_base
    (G : P × E → F) (f₂ : P × E → Z) (i : B → P × E) (D : B → E →L[ℂ] F)
    (hreal : ∀ b, (fderiv ℝ G (i b)).comp (ContinuousLinearMap.inr ℝ P E) =
      (D b).restrictScalars ℝ)
    (L : P →L[ℝ] Z)
    (hsecond : ∀ b, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) (i b))
    (T3 : Z →L[ℝ] P) (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P) (W : Submodule ℝ Z)
    (z : StabilizationTransition.SplitTotal (V := V)
      (fun b => joined (fderiv ℝ G (i b)) (fderiv ℝ f₂ (i b)) W)) :
    (totalHomeomorph G f₂ i D hreal L hsecond T3 hr hl W z).val.1 = z.val.1 := rfl

/-- Explicit fiber carrier identification for the actual derivatives. -/
theorem actual_fiber (G : P × E → F) (f₂ : P × E → Z) (x : P × E) (W : Submodule ℝ Z) :
    Nonempty (((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL).ker
      ≃L[ℝ] (joined (fderiv ℝ G x) (fderiv ℝ f₂ x) W).ker) :=
  ⟨fiberEquiv (fderiv ℝ G x) (fderiv ℝ f₂ x) W⟩
/-- The actual whole regular-locus endpoint map, with exact original
restricted-kernel carrier equivalences at every point. This producer is
independent of reference stabilizer choices and requires no compact lift. -/
theorem of_pointwise_data
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P) (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) (U : Submodule ℂ F) :
    let B := {x : P × E | u+x.2≠0 ∧ G x=0}
    ∃ H : StabilizationTransition.SplitTotal (V := U)
        (fun b : B => joined (fderiv ℝ G b.val) (fderiv ℝ f₂ b.val) W) ≃ₜ
      StabilizationTransition.SplitTotal (V := U)
        (fun b : B => ((D b.val).restrictScalars ℝ).coprod
          (CurvatureCoefficient.coupling G T3 W b.val)),
      (∀ z, (H z).val.1 = z.val.1) ∧
      (∀ z, (H z).val.2 = ((z.val.2.1.1.2,z.val.2.1.2),z.val.2.2)) ∧
      ∀ b : B, Nonempty
        (((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ b.val).coprod W.subtypeL).ker
          ≃L[ℝ] (joined (fderiv ℝ G b.val) (fderiv ℝ f₂ b.val) W).ker) := by
  let B := {x : P × E | u+x.2≠0 ∧ G x=0}
  let hreal := fun b : B => (hpoint b.val b.property.1 b.property.2).2.1
  refine ⟨totalHomeomorph G f₂ (fun b : B => b.val) (fun b : B => D b.val)
    hreal L (fun b => hsecond b.val) T3 hr hl W,?_,?_,?_⟩
  · intro z
    rfl
  · intro z
    rfl
  · intro b
    exact actual_fiber G f₂ b.val W
end Affine
end IndexTheory.Index.ActualAffineKernelFamily
#lint- only unusedArguments simpNF synTaut
