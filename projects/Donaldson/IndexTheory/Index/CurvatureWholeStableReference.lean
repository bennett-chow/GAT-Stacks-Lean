import IndexTheory.Index.CurvatureGivenReferenceFamily
import IndexTheory.Index.ActualAffineKernelFamily
import IndexTheory.Index.JoinedCurvatureKernelFamily
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureWholeStableReference
open Set Topology
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The zero endpoint is exactly the original affine joined equation. -/
theorem homotopy_zero (G : P × E → F) (f₁ f₂ : P × E → Z)
    (W : Submodule ℝ Z) (x : P × E) :
    JoinedCurvatureKernelFamily.family G f₁ f₂ W (x,0) =
      ActualAffineKernelFamily.joined (fderiv ℝ G x) (fderiv ℝ f₂ x) W := by
  simp [JoinedCurvatureKernelFamily.family,JoinedCurvatureKernelFamily.ambient]

/-- Actual joined-kernel fiber comparison with the exact spinor/W formula.
This proves linearity on the inherited actual fiber, not merely a whole-space
homeomorphism or a dimension match. -/
theorem affine_fiber
    (G : P × E → F) (f₂ : P × E → Z) (x : P × E) (D : E →L[ℂ] F)
    (hG : ContDiff ℝ ∞ G)
    (hreal : (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ)
    (S : F →L[ℝ] P × E) (hS : (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (L : P →L[ℝ] Z) (hsecond : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P) (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P) (W : Submodule ℝ Z) :
    ∃ e : (ActualAffineKernelFamily.joined (fderiv ℝ G x) (fderiv ℝ f₂ x) W).ker ≃L[ℝ]
      ((D.restrictScalars ℝ).coprod (CurvatureCoefficient.coupling G T3 W x)).ker,
      ∀ k, (e k).val = (k.val.1.2,k.val.2) := by
  have hform (p : P) (v : E) :
      (fderiv ℝ G x) (p,v) = D v + CurvatureCoefficient.coefficient G x p := by
    have hv : (fderiv ℝ G x) (0,v) = D v :=
      congrArg (fun T : E →L[ℝ] F => T v) hreal
    rw [show (p,v) = (0,v)+(p,0) by simp,map_add,hv]
    rfl
  have hfull : ContDiff ℝ ∞ G ∧ ∃ V : P × E →L[ℝ] F,
      (∀ p v, V (p,v) = D v + CurvatureCoefficient.coefficient G x p) ∧
      True ∧ True ∧ Function.Surjective V ∧ HasFDerivAt G V x ∧
      ∃ S : F →L[ℝ] P × E, V.comp S = ContinuousLinearMap.id ℝ F :=
    ⟨hG,fderiv ℝ G x,hform,trivial,trivial,
      fun y => ⟨S y,congrArg (fun A : F →L[ℝ] F => A y) hS⟩,
      (hG.differentiable (by simp)).differentiableAt.hasFDerivAt,S,hS⟩
  obtain ⟨_,B,hB,⟨e,he,_⟩,_⟩ := ComplexCurvatureStabilization.of_full_split
    G f₂ x D (CurvatureCoefficient.coefficient G x) (fun _ => True) (fun _ => True)
    hfull L hsecond T3 hr hl W
  have hb : B = CurvatureCoefficient.coefficient G x := by ext p; exact hB p
  subst B
  refine ⟨(ActualAffineKernelFamily.fiberEquiv (fderiv ℝ G x) (fderiv ℝ f₂ x) W).symm.trans e,?_⟩
  intro k
  exact he ((ActualAffineKernelFamily.fiberEquiv (fderiv ℝ G x) (fderiv ℝ f₂ x) W).symm k)

/-- Whole actual endpoint total-space comparison, with a genuine bounded
linear equivalence on EVERY actual joined kernel fiber. Same U and W remain
visible; the stable comparison may have the already specified W correction. -/
def Package (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₂ : P × E → Z) (W : Submodule ℝ Z) (U : Submodule ℂ F)
    (x₀ : {x : P × E | u+x.2≠0 ∧ G x=0}) : Prop :=
  ∃ O : Set {x : P × E | u+x.2≠0 ∧ G x=0}, IsOpen O ∧ x₀ ∈ O ∧
  ∃ H : StabilizationTransition.SplitTotal (V := U)
      (fun b : O => ActualAffineKernelFamily.joined (fderiv ℝ G b.val.val) (fderiv ℝ f₂ b.val.val) W) ≃ₜ
    StabilizationTransition.SplitTotal (V := W)
      (fun b : O => FiniteComplexStabilizer.complexAugmented U (D b.val.val)),
    (∀ z, (H z).val.1 = z.val.1) ∧
    ∀ b : O, ∃ Ξ :
      ((ActualAffineKernelFamily.joined (fderiv ℝ G b.val.val) (fderiv ℝ f₂ b.val.val) W).ker × U)
        ≃L[ℝ] ((FiniteComplexStabilizer.complexAugmented U (D b.val.val)).ker × W),
      ∀ k, (H ⟨(b,(k.1.val,k.2)),k.1.property⟩).val.2 = (((Ξ k).1 : E × U),(Ξ k).2)

theorem of_pointwise_data
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ x, (D x).IsFredholm) (hE : CompleteSpace E)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W]
    (x₀ : P × E) (hn : u+x₀.2≠0) (hz : G x₀=0)
    (honto : Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x₀).coprod W.subtypeL))
    (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (S : F →L[ℂ] E × U)
    (hS : (FiniteComplexStabilizer.complexAugmented U (D x₀)).comp S = ContinuousLinearMap.id ℂ F) :
    Package G D u f₂ W U ⟨x₀,hn,hz⟩ := by
  classical
  obtain ⟨O,ho,hx,R,S',hcR,hcS,hR,hS',Hc,hbase,hfiber⟩ :=
    CurvatureGivenReferenceFamily.of_pointwise_data G D u f₂ L hpoint hD hE hsecond
      T3 hr hl W x₀ hn hz honto U S hS
  let H₁ := ActualAffineKernelFamily.totalHomeomorph (V := U)
    G f₂ (fun b : O => b.val.val) (fun b : O => D b.val.val)
    (fun b => (hpoint b.val.val b.val.property.1 b.val.property.2).2.1)
    L (fun b => hsecond b.val.val) T3 hr hl W
  let H := H₁.trans Hc
  refine ⟨O,ho,hx,H,?_,?_⟩
  · intro z
    change (Hc (H₁ z)).val.1 = z.val.1
    rw [hbase]
    rfl
  · intro b
    obtain ⟨hg,hrl,S₀,hS₀⟩ := hpoint b.val.val b.val.property.1 b.val.property.2
    obtain ⟨e,he⟩ := affine_fiber G f₂ b.val.val (D b.val.val) hg hrl S₀ hS₀
      L (hsecond b.val.val) T3 hr hl W
    let Ξ := (e.prodCongr (ContinuousLinearEquiv.refl ℝ U)).trans
      (StableKernelComparison.realComplexEquivalence (D b.val.val)
        (CurvatureCoefficient.coupling G T3 W b.val.val) U (R b) (S' b) (hR b) (hS' b))
    refine ⟨Ξ,?_⟩
    intro k
    have himage : H₁ ⟨(b,(k.1.val,k.2)),k.1.property⟩ =
        ⟨(b,((e k.1).val,k.2)),(e k.1).property⟩ := by
      apply Subtype.ext
      change (b,((k.1.val.1.2,k.1.val.2),k.2)) = (b,((e k.1).val,k.2))
      rw [he]
    change (Hc (H₁ ⟨(b,(k.1.val,k.2)),k.1.property⟩)).val.2 = _
    rw [himage]
    exact hfiber b (e k.1,k.2)
end IndexTheory.Index.CurvatureWholeStableReference
#lint- only unusedArguments simpNF synTaut
