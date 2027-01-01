import IndexTheory.Index.CurvaturePhaseOrientation
import IndexTheory.Index.CurvatureWholeStableReference
import IndexTheory.Index.JoinedKernelCircleAction
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.JoinedEndpointPhaseOrientation
open Module
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Full original joined-endpoint phase square and determinant-cancelled
relative orientation. The maps to the coupled model are genuine bounded
linear equivalences with their exact spinor/W formulas. -/
def Package (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0}) : Prop :=
  letI := a
  ∀ (T3 : Z →L[ℝ] P), L.comp T3 = ContinuousLinearMap.id ℝ Z →
    T3.comp L = ContinuousLinearMap.id ℝ P →
    ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}) (W : Submodule ℝ Z),
      D (z • x).val = D x.val ∧
      let A₀ := ActualAffineKernelFamily.joined (fderiv ℝ G x.val) (fderiv ℝ f₂ x.val) W
      let A₁ := ActualAffineKernelFamily.joined (fderiv ℝ G (z • x).val) (fderiv ℝ f₂ (z • x).val) W
      let C₀ := CurvatureCoefficient.coupling G T3 W x.val
      let C₁ := CurvatureCoefficient.coupling G T3 W (z • x).val
      ∃ (J : A₀.ker ≃L[ℝ] A₁.ker)
        (e₀ : A₀.ker ≃L[ℝ] (((D x.val).restrictScalars ℝ).coprod C₀).ker)
        (e₁ : A₁.ker ≃L[ℝ] (((D x.val).restrictScalars ℝ).coprod C₁).ker),
        (∀ v, (J v).val = (PhaseKernelStabilization.shiftLinear (P := P) z v.val.1,v.val.2)) ∧
        (∀ v, (e₀ v).val = (v.val.1.2,v.val.2)) ∧
        (∀ v, (e₁ v).val = (v.val.1.2,v.val.2)) ∧
        ∀ (U : Submodule ℂ F) (R R₁ : F →L[ℝ] E × W) (S S₁ : F →L[ℂ] E × U)
          (hR : (((D x.val).restrictScalars ℝ).coprod C₀).comp R = ContinuousLinearMap.id ℝ F)
          (hR₁ : (((D x.val).restrictScalars ℝ).coprod C₁).comp R₁ = ContinuousLinearMap.id ℝ F)
          (hS : (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp S = ContinuousLinearMap.id ℂ F)
          (hS₁ : (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp S₁ = ContinuousLinearMap.id ℂ F)
          (m n r s : ℕ) (b : Basis (Fin m) ℝ A₀.ker)
          (uB : Basis (Fin n) ℂ U)
          (lB : Basis (Fin r) ℂ (FiniteComplexStabilizer.complexAugmented U (D x.val)).ker)
          (w : Basis (Fin s) ℝ W)
          (j : (Fin m ⊕ (Fin n × Fin 2)) ≃ ((Fin r × Fin 2) ⊕ Fin s))
          (o : Orientation ℝ A₀.ker (Fin m)),
          RealComplexStableOrientation.relativeOrientation (D x.val) C₁ U R₁ S₁ hR₁ hS₁
            ((b.map J.toLinearEquiv).map e₁.toLinearEquiv) uB lB w j
            (Orientation.map (Fin m) e₁.toLinearEquiv (Orientation.map (Fin m) J.toLinearEquiv o)) =
          RealComplexStableOrientation.relativeOrientation (D x.val) C₀ U R S hR hS
            (b.map e₀.toLinearEquiv) uB lB w j (Orientation.map (Fin m) e₀.toLinearEquiv o)

theorem of_pointwise_data
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₁ f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (hphase : PhaseKernelStabilization.Package G f₁ f₂ u)
    (horient : CurvaturePhaseOrientation.Package (Z := Z) G D u a) :
    Package G D u f₂ L a := by
  let := a
  intro T3 hr hl z x W
  obtain ⟨hD,ho⟩ := horient z x
  refine ⟨hD,?_⟩
  obtain ⟨ec,hec,hori⟩ := ho T3 W
  obtain ⟨hg0,hd0,S₀,hS₀⟩ := hpoint x.val x.property.1 x.property.2
  obtain ⟨hg1,hd1,S₁,hS₁⟩ := hpoint (z • x).val (z • x).property.1 (z • x).property.2
  rw [hD] at hd1
  obtain ⟨e₀,he₀⟩ := CurvatureWholeStableReference.affine_fiber
    G f₂ x.val (D x.val) hg0 hd0 S₀ hS₀ L (hsecond x.val) T3 hr hl W
  obtain ⟨e₁,he₁⟩ := CurvatureWholeStableReference.affine_fiber
    G f₂ (z • x).val (D x.val) hg1 hd1 S₁ hS₁ L (hsecond (z • x).val) T3 hr hl W
  have hj : ∃ J : (ActualAffineKernelFamily.joined (fderiv ℝ G x.val) (fderiv ℝ f₂ x.val) W).ker ≃L[ℝ]
      (ActualAffineKernelFamily.joined (fderiv ℝ G (z • x).val) (fderiv ℝ f₂ (z • x).val) W).ker,
      ∀ v, (J v).val = (PhaseKernelStabilization.shiftLinear (P := P) z v.val.1,v.val.2) := by
    have h : ∃ J : (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x.val,0)).ker ≃L[ℝ]
        (JoinedCurvatureKernelFamily.family G f₁ f₂ W ((z • x).val,0)).ker,
        ∀ v, (J v).val = (PhaseKernelStabilization.shiftLinear (P := P) z v.val.1,v.val.2) :=
      ⟨JoinedKernelCircleAction.fiberEquiv G f₁ f₂ u hphase a ha W z x 0,
        JoinedKernelCircleAction.fiberEquiv_apply G f₁ f₂ u hphase a ha W z x 0⟩
    have h₀ := congrArg ContinuousLinearMap.toLinearMap
      (CurvatureWholeStableReference.homotopy_zero G f₁ f₂ W x.val)
    have h₁ := congrArg ContinuousLinearMap.toLinearMap
      (CurvatureWholeStableReference.homotopy_zero G f₁ f₂ W (z • x).val)
    rw [h₀,h₁] at h
    exact h
  obtain ⟨J,hJ⟩ := hj
  refine ⟨J,e₀,e₁,hJ,he₀,he₁,?_⟩
  intro U R R₁ S S' hR hR₁ hS hS' m n r s b uB lB w j o
  have hsquare : J.trans e₁ = e₀.trans ec := by
    apply ContinuousLinearEquiv.ext
    funext v
    apply Subtype.ext
    change (e₁ (J v)).val = (ec (e₀ v)).val
    rw [he₁,hec,he₀,hJ]
    rfl
  have hb : (b.map J.toLinearEquiv).map e₁.toLinearEquiv =
      (b.map e₀.toLinearEquiv).map ec.toLinearEquiv := by
    ext i : 1
    exact congrArg (fun e => e (b i)) hsquare
  have hm : Orientation.map (Fin m) e₁.toLinearEquiv
      (Orientation.map (Fin m) J.toLinearEquiv o) =
      Orientation.map (Fin m) ec.toLinearEquiv (Orientation.map (Fin m) e₀.toLinearEquiv o) := by
    change ((Orientation.map (Fin m) J.toLinearEquiv).trans
      (Orientation.map (Fin m) e₁.toLinearEquiv)) o =
      ((Orientation.map (Fin m) e₀.toLinearEquiv).trans (Orientation.map (Fin m) ec.toLinearEquiv)) o
    rw [StableOrientationChoice.orientation_map_trans,StableOrientationChoice.orientation_map_trans]
    have he : J.toLinearEquiv.trans e₁.toLinearEquiv = e₀.toLinearEquiv.trans ec.toLinearEquiv :=
      congrArg ContinuousLinearEquiv.toLinearEquiv hsquare
    rw [he]
  rw [hb,hm]
  exact hori U R R₁ S S' hR hR₁ hS hS' m n r s (b.map e₀.toLinearEquiv) uB lB w j
    (Orientation.map (Fin m) e₀.toLinearEquiv o)
end IndexTheory.Index.JoinedEndpointPhaseOrientation
#lint- only unusedArguments simpNF synTaut
