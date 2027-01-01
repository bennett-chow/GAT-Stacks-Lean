import IndexTheory.Index.CompactFredholmStabilization
import IndexTheory.Index.FredholmRealification
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Linter

/-! Enlarge a finite real stabilizer INSIDE the original complex target.
The actual original target inclusion and bounded right inverses survive.
The reference complex kernels are literal kernels of actual complex operators.
This is an orientation prerequisite, not a determinant-orientation theorem. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FiniteComplexStabilizer
open Set Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def complexSpan (W : Submodule ℝ F) : Submodule ℂ F := Submodule.span ℂ (W : Set F)

theorem le_complexSpan (W : Submodule ℝ F) : W ≤ (complexSpan W).restrictScalars ℝ :=
  fun _ hw => Submodule.subset_span hw

theorem finiteDimensional_complexSpan (W : Submodule ℝ F) [FiniteDimensional ℝ W] :
    FiniteDimensional ℂ (complexSpan W) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp inferInstance).span)

/-- The real augmented operator uses the inclusion of the ACTUAL complex
subspace of the original target. The domain product retains its max norm. -/
abbrev augmented (U : Submodule ℂ F) (T : E →L[ℝ] F) : E × U →L[ℝ] F :=
  T.coprod (U.subtypeL.restrictScalars ℝ)

def enlargedRightInverse (W : Submodule ℝ F) (R : F →L[ℝ] E × W) :
    F →L[ℝ] E × complexSpan W :=
  CompactFredholmStabilization.enlargeRightInverse (le_complexSpan W) R

theorem comp_enlargedRightInverse (W : Submodule ℝ F) (T : E →L[ℝ] F)
    (R : F →L[ℝ] E × W)
    (hR : (CompactFredholmStabilization.augmented W T).comp R = ContinuousLinearMap.id ℝ F) :
    (augmented (complexSpan W) T).comp (enlargedRightInverse W R) = ContinuousLinearMap.id ℝ F :=
  CompactFredholmStabilization.comp_enlargeRightInverse (le_complexSpan W) T R hR

/-- A common COMPLEX stabilizing subspace exists even for a compact family
of merely REAL-linear Fredholm operators. No complex linearity of the
perturbed operators is assumed. -/
theorem exists_common_complex_stabilizer [CompleteSpace E] (K : Set (E →L[ℝ] F))
    (hK : IsCompact K) (hf : ∀ T ∈ K, T.IsFredholm) :
    ∃ U : Submodule ℂ F, FiniteDimensional ℂ U ∧
      ∀ T ∈ K, (∃ R : F →L[ℝ] E × U,
        (augmented U T).comp R = ContinuousLinearMap.id ℝ F) ∧
        FiniteDimensional ℝ (augmented U T).ker ∧
        (Module.finrank ℝ (augmented U T).ker : ℤ) =
          T.toLinearMap.index + 2 * Module.finrank ℂ U := by
  obtain ⟨W,hW,hR⟩ := CompactFredholmStabilization.exists_common_stabilizer K hK hf
  let : FiniteDimensional ℝ W := hW
  let U := complexSpan W
  let : FiniteDimensional ℂ U := finiteDimensional_complexSpan W
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  let : FiniteDimensional ℝ (U.restrictScalars ℝ) :=
    ((U.restrictScalarsEquiv ℝ).restrictScalars ℝ).symm.finiteDimensional
  refine ⟨U,inferInstance,?_⟩
  intro T hT
  obtain ⟨R,hr⟩ := hR T hT
  have hs : Function.Surjective (augmented U T) := fun y =>
    ⟨enlargedRightInverse W R y,congrArg (fun A : F →L[ℝ] F => A y)
      (comp_enlargedRightInverse W T R hr)⟩
  refine ⟨⟨enlargedRightInverse W R,comp_enlargedRightInverse W T R hr⟩,
    CompactFredholmStabilization.finiteDimensional_augmented_kernel
      (U.restrictScalars ℝ) T (hf T hT),?_⟩
  have hd := CompactFredholmStabilization.stabilized_kernel_dimension
    (U.restrictScalars ℝ) T (hf T hT) hs
  change (Module.finrank ℝ (augmented U T).ker : ℤ) = T.toLinearMap.index + Module.finrank ℝ U at hd
  rw [finrank_real_of_complex] at hd
  exact_mod_cast hd

section ComplexReference
variable {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]

/-- At a genuinely complex-linear reference, the SAME stabilization is a
complex-linear operator on the literal original domain times U. -/
abbrev complexAugmented (U : Submodule ℂ F) (D : EC →L[ℂ] F) : EC × U →L[ℂ] F :=
  D.coprod U.subtypeL

theorem restrict_complexAugmented (U : Submodule ℂ F) (D : EC →L[ℂ] F) :
    (complexAugmented U D).restrictScalars ℝ = augmented U (D.restrictScalars ℝ) := rfl

/-- The reference real kernel and complex kernel are identified by the
identity on original ambient vectors, with the original subtype topologies. -/
def referenceKernelEquiv (U : Submodule ℂ F) (D : EC →L[ℂ] F) :
    (augmented U (D.restrictScalars ℝ)).ker ≃L[ℝ] (complexAugmented U D).ker where
  toLinearEquiv := realificationKernelEquiv (complexAugmented U D)
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem referenceKernelEquiv_apply (U : Submodule ℂ F) (D : EC →L[ℂ] F)
    (x : (augmented U (D.restrictScalars ℝ)).ker) :
    (referenceKernelEquiv U D x : EC × U) = x := rfl

theorem finiteDimensional_referenceKernel (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (D : EC →L[ℂ] F) (hD : D.IsFredholm) :
    FiniteDimensional ℂ (complexAugmented U D).ker := by
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  let : FiniteDimensional ℝ (U.restrictScalars ℝ) :=
    ((U.restrictScalarsEquiv ℝ).restrictScalars ℝ).symm.finiteDimensional
  let : FiniteDimensional ℝ (augmented U (D.restrictScalars ℝ)).ker :=
    CompactFredholmStabilization.finiteDimensional_augmented_kernel
      (U.restrictScalars ℝ) (D.restrictScalars ℝ) (isFredholm_realification D hD)
  let : FiniteDimensional ℝ (complexAugmented U D).ker := (referenceKernelEquiv U D).finiteDimensional
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _

theorem referenceKernel_dimension (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (D : EC →L[ℂ] F) (hD : D.IsFredholm)
    (hs : Function.Surjective (augmented U (D.restrictScalars ℝ))) :
    (Module.finrank ℂ (complexAugmented U D).ker : ℤ) =
      D.toLinearMap.index + Module.finrank ℂ U := by
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  let : FiniteDimensional ℝ (U.restrictScalars ℝ) :=
    ((U.restrictScalarsEquiv ℝ).restrictScalars ℝ).symm.finiteDimensional
  have hd := CompactFredholmStabilization.stabilized_kernel_dimension
    (U.restrictScalars ℝ) (D.restrictScalars ℝ) (isFredholm_realification D hD) hs
  change (Module.finrank ℝ (augmented U (D.restrictScalars ℝ)).ker : ℤ) =
    (D.restrictScalars ℝ).toLinearMap.index + Module.finrank ℝ U at hd
  rw [(referenceKernelEquiv U D).toLinearEquiv.finrank_eq,index_realification,
    finrank_real_of_complex,finrank_real_of_complex] at hd
  push_cast at hd
  omega
end ComplexReference
section ActualFamily
variable {EC FC B : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]
  [NormedAddCommGroup FC] [NormedSpace ℂ FC]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A genuine affine complex family has one finite COMPLEX stabilization
on any compact set of original coefficients, retaining the actual original
complex kernel and its analytic index. -/
theorem exists_of_complex_affine_family
    (V : B →L[ℝ] (EC →L[ℂ] FC)) (D₀ : EC →L[ℂ] FC) (A : B → EC →L[ℂ] FC)
    (hA : ∀ b, A b = D₀ + V b) (hf : ∀ b, (A b).IsFredholm)
    (hE : CompleteSpace EC) (K : Set B) (hK : IsCompact K) :
    ∃ U : Submodule ℂ FC, FiniteDimensional ℂ U ∧
      ∀ b ∈ K, (∃ R : FC →L[ℝ] EC × U,
        (augmented U ((A b).restrictScalars ℝ)).comp R = ContinuousLinearMap.id ℝ FC) ∧
        FiniteDimensional ℂ (complexAugmented U (A b)).ker ∧
        (Module.finrank ℂ (complexAugmented U (A b)).ker : ℤ) =
          (A b).toLinearMap.index + Module.finrank ℂ U := by
  let := hE
  have hAc : Continuous A := (continuous_const.add V.continuous).congr (fun b => (hA b).symm)
  let D := fun b => (A b).restrictScalars ℝ
  have hc : Continuous D := (ContinuousLinearMap.continuous_restrictScalars ℝ).comp hAc
  obtain ⟨U,hU,hall⟩ := exists_common_complex_stabilizer (D '' K) (hK.image hc)
    (by rintro T ⟨b,_,rfl⟩; exact isFredholm_realification (A b) (hf b))
  let : FiniteDimensional ℂ U := hU
  refine ⟨U,hU,?_⟩
  intro b hb
  obtain ⟨R,hR⟩ := (hall (D b) ⟨b,hb,rfl⟩).1
  have hs : Function.Surjective (augmented U ((A b).restrictScalars ℝ)) := fun y =>
    ⟨R y,congrArg (fun T : FC →L[ℝ] FC => T y) hR⟩
  exact ⟨⟨R,hR⟩,finiteDimensional_referenceKernel U (A b) (hf b),
    referenceKernel_dimension U (A b) (hf b) hs⟩
end ActualFamily
end IndexTheory.Index.FiniteComplexStabilizer
#lint- only unusedArguments simpNF synTaut
