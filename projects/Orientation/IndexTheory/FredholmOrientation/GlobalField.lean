import IndexTheory.Index.UniformContinuousKernelOrientation
import IndexTheory.FredholmOrientation.ComplexStabilizerNeighborhood
import IndexTheory.FredholmOrientation.IndexStrata
import Mathlib.Tactic.Linter

/-! Public composition of the existing arbitrary-base orientation machinery.
The actual index determines uniform ranks. No continuous global choice of
right inverse, compactness, or connectedness of the base is required. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.GlobalField

open Module Set Topology IndexTheory.Index

variable {B E F W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The owner's continuous orientation-cover section on every topological
base, including the empty base, for one retained complex stabilizer. Both
right inverses are pointwise data; their global continuity is not assumed. -/
theorem of_reference
    (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F)
    (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (R : B → F →L[ℝ] E × W) (S : B → F →L[ℂ] E × U)
    (hR : ∀ x, (((D x).restrictScalars ℝ).coprod (C x)).comp (R x) =
      ContinuousLinearMap.id ℝ F)
    (hS : ∀ x, (FiniteComplexStabilizer.complexAugmented U (D x)).comp (S x) =
      ContinuousLinearMap.id ℂ F)
    (hD : Continuous D) (hC : Continuous C) (hf : ∀ x, (D x).IsFredholm)
    (ind : ℤ) (hi : ∀ x, (D x).toLinearMap.index = ind) :
    UniformContinuousKernelOrientation.Package D C U R S hR hS := by
  classical
  apply UniformContinuousKernelOrientation.of_package D C U R S hR hS hD hC
  cases isEmpty_or_nonempty B with
  | inl hB =>
    let : IsEmpty B := hB
    let n := finrank ℂ U
    let s := finrank ℝ W
    refine ⟨s, n, n, s, (fun x => isEmptyElim x), finBasis ℂ U,
      (fun x => isEmptyElim x), finBasis ℝ W,
      Equiv.sumComm (Fin s) (Fin n × Fin 2), ?_⟩
    intro oW x
    exact isEmptyElim x
  | inr hB =>
    let x₀ : B := hB.some
    exact UniformKernelOrientation.exists_package D C U R S hR hS hD hC hf x₀
      (fun x => (hi x).trans (hi x₀).symm)

/-- Construct the common complex reference near a compact set, then use
the original arbitrary-base field on the entire resulting open neighborhood.
The real perturbation W, original operators, and supplied right inverses are
restricted literally to that neighborhood. -/
theorem exists_neighborhood
    (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F)
    (R : B → F →L[ℝ] E × W)
    (hR : ∀ x, (((D x).restrictScalars ℝ).coprod (C x)).comp (R x) =
      ContinuousLinearMap.id ℝ F)
    (hD : Continuous D) (hC : Continuous C) (hf : ∀ x, (D x).IsFredholm)
    (ind : ℤ) (hi : ∀ x, (D x).toLinearMap.index = ind)
    (K : Set B) (hK : IsCompact K) :
    ∃ U : Submodule ℂ F, FiniteDimensional ℂ U ∧
      ∃ O : Set B, IsOpen O ∧ K ⊆ O ∧
        ∃ S : O → F →L[ℂ] E × U,
        ∃ hS : ∀ x : O, (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp
          (S x) = ContinuousLinearMap.id ℂ F,
          UniformContinuousKernelOrientation.Package
            (fun x : O => D x.val) (fun x : O => C x.val) U
            (fun x : O => R x.val) S (fun x => hR x.val) hS := by
  obtain ⟨U, hU, O, hO, hKO, hs⟩ :=
    ComplexStabilizerNeighborhood.exists_neighborhood D hD K hK (fun x _ => hf x)
  let : FiniteDimensional ℂ U := hU
  choose S hS using fun x : O => hs x.val x.property
  refine ⟨U, hU, O, hO, hKO, S, hS, ?_⟩
  exact of_reference (fun x : O => D x.val) (fun x : O => C x.val) U
    (fun x : O => R x.val) S (fun x => hR x.val) hS
    (hD.comp continuous_subtype_val) (hC.comp continuous_subtype_val)
    (fun x => hf x.val) ind (fun x => hi x.val)

/-- An arbitrary continuous Fredholm family is covered by its clopen index
strata. With the retained common stabilizer, each stratum carries the owner's
actual fixed-rank continuous field; no connectedness assumption is added. -/
theorem on_index_stratum
    (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F)
    (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (R : B → F →L[ℝ] E × W) (S : B → F →L[ℂ] E × U)
    (hR : ∀ x, (((D x).restrictScalars ℝ).coprod (C x)).comp (R x) =
      ContinuousLinearMap.id ℝ F)
    (hS : ∀ x, (FiniteComplexStabilizer.complexAugmented U (D x)).comp (S x) =
      ContinuousLinearMap.id ℂ F)
    (hD : Continuous D) (hC : Continuous C) (hf : ∀ x, (D x).IsFredholm)
    (k : ℤ) :
    IsClopen {x | (D x).toLinearMap.index = k} ∧
      UniformContinuousKernelOrientation.Package
        (fun x : {x | (D x).toLinearMap.index = k} => D x.val)
        (fun x : {x | (D x).toLinearMap.index = k} => C x.val) U
        (fun x => R x.val) (fun x => S x.val) (fun x => hR x.val) (fun x => hS x.val) := by
  refine ⟨IndexStrata.isClopen_stratum D hD hf k, ?_⟩
  exact of_reference _ _ U _ _ _ _
    (hD.comp continuous_subtype_val) (hC.comp continuous_subtype_val)
    (fun x => hf x.val) k (fun x => x.property)

end IndexTheory.FredholmOrientation.GlobalField

#lint- only unusedArguments simpNF checkType synTaut
