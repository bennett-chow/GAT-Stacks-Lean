import IndexTheory.Index.CompactFredholmStabilization
import IndexTheory.Index.FredholmRealification
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ComplexFredholmStabilization
open Set Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Real stabilization starts with the SAME complex Fredholm operator.
Neither complex linearity of a real perturbation nor endpoint surjectivity
is assumed. The actual open kernel coordinates are constructed outputs. -/
theorem exists_real_stabilization (D : E →L[ℂ] F) (hD : D.IsFredholm)
    (hE : CompleteSpace E) :
    ∃ p : (D.restrictScalars ℝ).FredholmPackage,
      IsOpen (FredholmStabilization.regularDomain p) ∧
      D.restrictScalars ℝ ∈ FredholmStabilization.regularDomain p ∧
      ∀ T ∈ FredholmStabilization.regularDomain p,
        (FredholmStabilization.augmented p T).comp
          (FredholmStabilization.nearbyRightInverse p T) = ContinuousLinearMap.id ℝ F ∧
        Nonempty ((D.restrictScalars ℝ).ker ≃L[ℝ]
          (FredholmStabilization.augmented p T).ker) ∧
        FiniteDimensional ℝ (FredholmStabilization.augmented p T).ker := by
  let := hE
  obtain ⟨p⟩ := (isFredholm_realification D hD).nonempty_fredholmPackage
  exact ⟨p,FredholmStabilization.isOpen_regularDomain p,
    FredholmStabilization.center_mem_regularDomain p,
    fun _ hT => ⟨FredholmStabilization.comp_nearbyRightInverse p hT,
      ⟨FredholmStabilization.nearbyKernelEquiv p hT⟩,
      FredholmStabilization.finiteDimensional_nearbyKernel p hT⟩⟩

/-- Along a compact family of genuine complex Fredholm operators, one
real finite stabilization has the doubled original complex index. -/
theorem exists_real_stabilizer_of_compact_complex_family [CompleteSpace E]
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (D : P → E →L[ℂ] F) (hD : Continuous D) (hf : ∀ p, (D p).IsFredholm) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∀ p, (∃ R : F →L[ℝ] E × W,
        (CompactFredholmStabilization.augmented W ((D p).restrictScalars ℝ)).comp R =
          ContinuousLinearMap.id ℝ F) ∧
        FiniteDimensional ℝ (CompactFredholmStabilization.augmented W ((D p).restrictScalars ℝ)).ker ∧
        (Module.finrank ℝ (CompactFredholmStabilization.augmented W ((D p).restrictScalars ℝ)).ker : ℤ) =
          2 * (D p).toLinearMap.index + Module.finrank ℝ W := by
  let A := fun p => (D p).restrictScalars ℝ
  have hc : Continuous A := (ContinuousLinearMap.continuous_restrictScalars ℝ).comp hD
  obtain ⟨W,hW,hall⟩ := CompactFredholmStabilization.exists_common_stabilizer_with_kernel_dimension
    (range A) (isCompact_range hc) (by
      rintro T ⟨p,rfl⟩
      exact isFredholm_realification (D p) (hf p))
  refine ⟨W,hW,?_⟩
  intro p
  have h := hall (A p) ⟨p,rfl⟩
  change (∃ R, (CompactFredholmStabilization.augmented W ((D p).restrictScalars ℝ)).comp R = _) ∧
    FiniteDimensional ℝ _ ∧ _ at h
  rw [index_realification] at h
  exact h

/-- A compact set of genuine affine coefficients admits a common real
stabilization. Operator-norm continuity follows from the actual bounded
coefficient map rather than a pointwise continuity premise. -/
theorem exists_stabilizer_of_affine_family {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (V : B →L[ℝ] (E →L[ℂ] F)) (D₀ : E →L[ℂ] F) (A : B → E →L[ℂ] F)
    (hA : ∀ b, A b = D₀ + V b) (hf : ∀ b, (A b).IsFredholm) (hE : CompleteSpace E)
    (K : Set B) (hK : IsCompact K) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∀ b ∈ K, (∃ R : F →L[ℝ] E × W,
        (CompactFredholmStabilization.augmented W ((A b).restrictScalars ℝ)).comp R =
          ContinuousLinearMap.id ℝ F) ∧
        FiniteDimensional ℝ (CompactFredholmStabilization.augmented W ((A b).restrictScalars ℝ)).ker ∧
        (Module.finrank ℝ (CompactFredholmStabilization.augmented W ((A b).restrictScalars ℝ)).ker : ℤ) =
          2 * (A b).toLinearMap.index + Module.finrank ℝ W := by
  let := hE
  have hAc : Continuous A := (continuous_const.add V.continuous).congr (fun b => (hA b).symm)
  let DR := fun b => (A b).restrictScalars ℝ
  have hc : Continuous DR := (ContinuousLinearMap.continuous_restrictScalars ℝ).comp hAc
  obtain ⟨W,hW,hall⟩ := CompactFredholmStabilization.exists_common_stabilizer_with_kernel_dimension
    (DR '' K) (hK.image hc) (by rintro T ⟨b,_,rfl⟩; exact isFredholm_realification (A b) (hf b))
  refine ⟨W,hW,?_⟩
  intro b hb
  have h := hall (DR b) ⟨b,hb,rfl⟩
  change (∃ R, (CompactFredholmStabilization.augmented W ((A b).restrictScalars ℝ)).comp R = _) ∧
    FiniteDimensional ℝ _ ∧ _ at h
  rw [index_realification] at h
  exact h

end IndexTheory.Index.ComplexFredholmStabilization
#lint- only unusedArguments simpNF synTaut
