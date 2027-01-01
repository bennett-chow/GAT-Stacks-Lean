import IndexTheory.Index.ComplexCurvatureStabilization
import IndexTheory.Index.RealComplexStableOrientation
import IndexTheory.Index.ComplexRightInverse
import IndexTheory.Index.FiniteCokernelSurjectivity
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureStableReference
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Use a specified genuine complex reference at the same point. This
version preserves a reference stabilizer supplied by a local complex bundle;
only the required real right inverse is constructed from actual surjectivity. -/
theorem of_given_reference
    (G : P × E → F) (f₂ : P × E → Z) (x : P × E)
    (D : E →L[ℂ] F) (hD : D.IsFredholm) (b : P → F)
    (Q R : (P × E →L[ℝ] F) → Prop)
    (hs : ContDiff ℝ ∞ G ∧ ∃ V : P × E →L[ℝ] F,
      (∀ p v, V (p,v) = D v + b p) ∧ Q V ∧ R V ∧ Function.Surjective V ∧
        HasFDerivAt G V x ∧ ∃ S : F →L[ℝ] P × E,
          V.comp S = ContinuousLinearMap.id ℝ F)
    (L : P →L[ℝ] Z)
    (hf : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W]
    (honto : Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL))
    (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (S : F →L[ℂ] E × U)
    (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)
    [FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U D).ker] :
    ∃ B : P →L[ℝ] F, (∀ p, B p = b p) ∧
      ∃ e : ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL).ker
          ≃L[ℝ] ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL))).ker,
      (∀ k, (e k).val = (k.val.1.val.2,k.val.2)) ∧
      (∀ y, (e.symm y).val.1.val.1 = T3 (W.subtypeL y.val.2)) ∧
      ∃ A : F →L[ℝ] E × W,
      ∃ hA : ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL))).comp A =
          ContinuousLinearMap.id ℝ F,
        FiniteDimensional ℝ
          ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL).ker ∧
      ∃ Ξ : (((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL).ker × U)
          ≃L[ℝ] ((FiniteComplexStabilizer.complexAugmented U D).ker × W),
        Ξ = (e.prodCongr (ContinuousLinearEquiv.refl ℝ U)).trans
          (StableKernelComparison.realComplexEquivalence D (B.comp (T3.comp W.subtypeL))
            U A S hA hS) := by
  obtain ⟨_,B,hB,⟨e,he,hi⟩,ht⟩ := ComplexCurvatureStabilization.of_full_split
    G f₂ x D b Q R hs L hf T3 hright hleft W
  obtain ⟨A,hA⟩ := exists_rightInverse_coprod_of_fredholm_surjective
    (D.restrictScalars ℝ) (B.comp (T3.comp W.subtypeL)) (isFredholm_realification D hD) (ht honto)
  let : FiniteDimensional ℝ ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL))).ker :=
    RealComplexStableOrientation.finiteDimensional_kernel D (B.comp (T3.comp W.subtypeL)) U A S hA hS
  exact ⟨B,hB,e,he,hi,A,hA,e.symm.finiteDimensional,
    (e.prodCongr (ContinuousLinearEquiv.refl ℝ U)).trans
      (StableKernelComparison.realComplexEquivalence D (B.comp (T3.comp W.subtypeL)) U A S hA hS),rfl⟩

/-- Actual affine curvature kernels compare stably to finite COMPLEX
reference kernels. Both bounded right inverses are produced from genuine
Fredholm/surjectivity inputs. The original real W factor is retained. -/
theorem of_full_split
    (G : P × E → F) (f₂ : P × E → Z) (x : P × E)
    (D : E →L[ℂ] F) (hD : D.IsFredholm) (hE : CompleteSpace E) (b : P → F)
    (Q R : (P × E →L[ℝ] F) → Prop)
    (hs : ContDiff ℝ ∞ G ∧ ∃ V : P × E →L[ℝ] F,
      (∀ p v, V (p,v) = D v + b p) ∧ Q V ∧ R V ∧ Function.Surjective V ∧
        HasFDerivAt G V x ∧ ∃ S : F →L[ℝ] P × E,
          V.comp S = ContinuousLinearMap.id ℝ F)
    (L : P →L[ℝ] Z)
    (hf : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W]
    (honto : Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL)) :
    ∃ B : P →L[ℝ] F, (∀ p, B p = b p) ∧
      ∃ e : ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL).ker
          ≃L[ℝ] ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL))).ker,
      (∀ k, (e k).val = (k.val.1.val.2,k.val.2)) ∧
      (∀ y, (e.symm y).val.1.val.1 = T3 (W.subtypeL y.val.2)) ∧
      ∃ U : Submodule ℂ F, FiniteDimensional ℂ U ∧
      ∃ S : F →L[ℂ] E × U,
      ∃ hS : (FiniteComplexStabilizer.complexAugmented U D).comp S =
          ContinuousLinearMap.id ℂ F,
        FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U D).ker ∧
      ∃ A : F →L[ℝ] E × W,
      ∃ hA : ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL))).comp A =
          ContinuousLinearMap.id ℝ F,
        FiniteDimensional ℝ
          ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL).ker ∧
      ∃ Ξ : (((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL).ker × U)
          ≃L[ℝ] ((FiniteComplexStabilizer.complexAugmented U D).ker × W),
        Ξ = (e.prodCongr (ContinuousLinearEquiv.refl ℝ U)).trans
          (StableKernelComparison.realComplexEquivalence D (B.comp (T3.comp W.subtypeL))
            U A S hA hS) := by
  obtain ⟨U,hU,hall⟩ := ComplexRightInverse.exists_of_complex_affine_family
    (0 : ℝ →L[ℝ] (E →L[ℂ] F)) D (fun _ => D)
    (by intro a; simp) (fun _ => hD) hE ({0} : Set ℝ) isCompact_singleton
  obtain ⟨⟨S,hS,_⟩,hK,_⟩ := hall 0 (by simp)
  let : FiniteDimensional ℂ U := hU
  let : FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U D).ker := hK
  obtain ⟨B,hB,e,he,hi,A,hA,hfin,Ξ,hΞ⟩ := of_given_reference
    G f₂ x D hD b Q R hs L hf T3 hright hleft W honto U S hS
  exact ⟨B,hB,e,he,hi,U,hU,S,hS,hK,A,hA,hfin,Ξ,hΞ⟩

end IndexTheory.Index.CurvatureStableReference
#lint- only unusedArguments simpNF synTaut
