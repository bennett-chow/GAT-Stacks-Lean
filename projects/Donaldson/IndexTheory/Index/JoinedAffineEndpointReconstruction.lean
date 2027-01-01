import IndexTheory.Index.AffineKernelAmbientInverse
import IndexTheory.Index.JoinedCurvatureKernelFamily
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.JoinedAffineEndpointReconstruction
open Module
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual homotopy at zero and the actual affine joined equation have
identical submodules of the same original ambient product. -/
def zeroEquiv (G : P × E → F) (f₁ f₂ : P × E → Z)
    (W : Submodule ℝ Z) (x : P × E) :
    (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x,0)).ker ≃L[ℝ]
      (ActualAffineKernelFamily.joined (fderiv ℝ G x) (fderiv ℝ f₂ x) W).ker :=
  (LinearIsometryEquiv.ofEq _ _
    (congrArg (fun A : (P × E) × W →L[ℝ] F × Z => A.ker)
      (CurvatureWholeStableReference.homotopy_zero G f₁ f₂ W x))).toContinuousLinearEquiv

theorem zeroEquiv_apply (G : P × E → F) (f₁ f₂ : P × E → Z)
    (W : Submodule ℝ Z) (x : P × E)
    (v : (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x,0)).ker) :
    (zeroEquiv G f₁ f₂ W x v).val = v.val := rfl

theorem zeroEquiv_symm_apply (G : P × E → F) (f₁ f₂ : P × E → Z)
    (W : Submodule ℝ Z) (x : P × E)
    (v : (ActualAffineKernelFamily.joined (fderiv ℝ G x) (fderiv ℝ f₂ x) W).ker) :
    ((zeroEquiv G f₁ f₂ W x).symm v).val = v.val := rfl

/-- Construct the exact endpoint comparison into the actual joined homotopy
kernel. Its original ambient formula is the fixed T3 reconstruction. -/
theorem exists_endpoint
    (G : P × E → F) (f₁ f₂ : P × E → Z) (x : P × E) (D : E →L[ℂ] F)
    (hG : ContDiff ℝ ∞ G)
    (hreal : (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ)
    (S : F →L[ℝ] P × E) (hS : (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (L : P →L[ℝ] Z)
    (hsecond : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P) (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P) (W : Submodule ℝ Z) :
    ∃ q : ((D.restrictScalars ℝ).coprod (CurvatureCoefficient.coupling G T3 W x)).ker ≃L[ℝ]
        (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x,0)).ker,
      ∀ v, (q v).val = AffineKernelAmbientInverse.reconstruct T3 W v.val := by
  obtain ⟨e,_,hi⟩ := AffineKernelAmbientInverse.exists_fiber
    G f₂ x D hG hreal S hS L hsecond T3 hr hl W
  refine ⟨e.symm.trans (zeroEquiv G f₁ f₂ W x).symm,?_⟩
  intro v
  exact hi v

/-- Equality of finite model ranks follows from the genuine fiber maps,
including rank zero. This does not infer continuity from dimension alone. -/
theorem rank_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m n : ℕ} (b : Basis (Fin m) ℝ X)
    (q : X ≃L[ℝ] Y) (e : (Fin n → ℝ) ≃L[ℝ] Y) : n = m := by
  have h := ((e.trans q.symm).trans b.equivFunL).toLinearEquiv.finrank_eq
  simpa using h

end IndexTheory.Index.JoinedAffineEndpointReconstruction
#lint- only unusedArguments simpNF checkType synTaut
