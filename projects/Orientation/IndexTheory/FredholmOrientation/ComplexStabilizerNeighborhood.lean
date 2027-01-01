import IndexTheory.Index.ComplexKernelFrames
import Mathlib.Tactic.Linter

/-! A fixed finite complex stabilizer remains valid on an open neighborhood.
The stabilizer is a literal subspace of the original target, with its original
inclusion. No local compactness or nonemptiness of the base is assumed. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.ComplexStabilizerNeighborhood

open Set Topology IndexTheory.Index

variable {B E F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The operators with an actual bounded complex-linear right inverse. -/
def splitDomain : Set (E →L[ℂ] F) :=
  {T | ∃ R : F →L[ℂ] E, T.comp R = ContinuousLinearMap.id ℂ F}

/-- Split surjectivity is open, using the existing explicit complex kernel
coordinates rather than a new choice of ambient carrier. -/
theorem isOpen_splitDomain : IsOpen (splitDomain (E := E) (F := F)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro T ⟨R, hR⟩
  exact Filter.mem_of_superset
    ((ComplexKernelFrames.isOpen_domain T R hR).mem_nhds
      (ComplexKernelFrames.center_mem_domain T R hR))
    (fun S hS => ⟨ComplexKernelFrames.rightInverse T R hR S,
      ComplexKernelFrames.comp_rightInverse T R hR hS⟩)

/-- The full validity domain of one retained complex stabilizer. -/
def stabilizedDomain (D : B → E →L[ℂ] F) (U : Submodule ℂ F) : Set B :=
  {x | ∃ S : F →L[ℂ] E × U,
    (FiniteComplexStabilizer.complexAugmented U (D x)).comp S =
      ContinuousLinearMap.id ℂ F}

theorem isOpen_stabilizedDomain (D : B → E →L[ℂ] F) (hD : Continuous D)
    (U : Submodule ℂ F) [FiniteDimensional ℂ U] :
    IsOpen (stabilizedDomain D U) := by
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  have hA : Continuous (fun x => FiniteComplexStabilizer.complexAugmented U (D x)) := by
    change Continuous (fun x => (D x).comp (ContinuousLinearMap.fst ℂ E U) +
      U.subtypeL.comp (ContinuousLinearMap.snd ℂ E U))
    exact (hD.clm_comp continuous_const).add continuous_const
  exact isOpen_splitDomain.preimage hA

/-- Compact Fredholm families have one common complex stabilizer on an open
neighborhood of the entire compact set. The neighborhood itself need not be
compact, and the result includes the empty compact set. -/
theorem exists_neighborhood (D : B → E →L[ℂ] F) (hD : Continuous D)
    (K : Set B) (hK : IsCompact K) (hf : ∀ x ∈ K, (D x).IsFredholm) :
    ∃ U : Submodule ℂ F, FiniteDimensional ℂ U ∧
      ∃ O : Set B, IsOpen O ∧ K ⊆ O ∧
        ∀ x ∈ O, ∃ S : F →L[ℂ] E × U,
          (FiniteComplexStabilizer.complexAugmented U (D x)).comp S =
            ContinuousLinearMap.id ℂ F := by
  have hd : Continuous (fun x => (D x).restrictScalars ℝ) :=
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp hD
  obtain ⟨U, hU, hcommon⟩ := FiniteComplexStabilizer.exists_common_complex_stabilizer
    ((fun x => (D x).restrictScalars ℝ) '' K) (hK.image hd)
    (by rintro T ⟨x, hx, rfl⟩; exact isFredholm_realification (D x) (hf x hx))
  let : FiniteDimensional ℂ U := hU
  refine ⟨U, hU, stabilizedDomain D U, isOpen_stabilizedDomain D hD U, ?_, ?_⟩
  · intro x hx
    obtain ⟨R, hR⟩ := (hcommon ((D x).restrictScalars ℝ) ⟨x, hx, rfl⟩).1
    exact ⟨ComplexRightInverse.complexPart R, ComplexRightInverse.comp_complexPart
      (FiniteComplexStabilizer.complexAugmented U (D x)) R hR⟩
  · intro x hx
    exact hx

end IndexTheory.FredholmOrientation.ComplexStabilizerNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
