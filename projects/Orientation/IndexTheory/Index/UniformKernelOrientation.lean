import IndexTheory.Index.GlobalKernelOrientation
import IndexTheory.Index.UniformStableRanks
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.UniformKernelOrientation
open Module
variable {B E F W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F) (U : Submodule ℂ F)
  (R : B → F →L[ℝ] E × W) (S : B → F →L[ℂ] E × U)
  (hR : ∀ x, (((D x).restrictScalars ℝ).coprod (C x)).comp (R x) = ContinuousLinearMap.id ℝ F)
  (hS : ∀ x, (FiniteComplexStabilizer.complexAugmented U (D x)).comp (S x) = ContinuousLinearMap.id ℂ F)

/-- Actual fixed finite index models, one explicit reindexing convention,
and the globally selected original kernel orientation field, locally constant
in the genuine frames, for every choice of orientation of original real W. -/
def Package : Prop :=
  ∃ m n r s : ℕ,
  ∃ b : ∀ x, Basis (Fin m) ℝ (((D x).restrictScalars ℝ).coprod (C x)).ker,
  ∃ u : Basis (Fin n) ℂ U,
  ∃ l : ∀ x, Basis (Fin r) ℂ (FiniteComplexStabilizer.complexAugmented U (D x)).ker,
  ∃ w : Basis (Fin s) ℝ W,
  ∃ j : (Fin m ⊕ (Fin n × Fin 2)) ≃ ((Fin r × Fin 2) ⊕ Fin s),
    ∀ oW : Orientation ℝ W (Fin s),
      GlobalKernelOrientation.LocallyFramed D C U R S hR hS b u l w j oW

/-- Produce all fixed-rank models and the index convention from the SAME
actual analytic index and actual stable kernel equivalence. No uniform rank,
orientation family or continuous global inverse is assumed. -/
theorem exists_package [CompleteSpace E] [FiniteDimensional ℝ W] [FiniteDimensional ℂ U]
    (hD : Continuous D) (hC : Continuous C) (hf : ∀ x, (D x).IsFredholm)
    (x₀ : B) (hi : ∀ x, (D x).toLinearMap.index = (D x₀).toLinearMap.index) :
    Package D C U R S hR hS := by
  let fk (x : B) : FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U (D x)).ker :=
    FiniteComplexStabilizer.finiteDimensional_referenceKernel U (D x) (hf x)
  let fr (x : B) : FiniteDimensional ℝ (((D x).restrictScalars ℝ).coprod (C x)).ker := by
    let : FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U (D x)).ker := fk x
    exact RealComplexStableOrientation.finiteDimensional_kernel (D x) (C x) U (R x) (S x) (hR x) (hS x)
  let m := finrank ℝ (((D x₀).restrictScalars ℝ).coprod (C x₀)).ker
  let n := finrank ℂ U
  let r := finrank ℂ (FiniteComplexStabilizer.complexAugmented U (D x₀)).ker
  let s := finrank ℝ W
  let b : ∀ x, Basis (Fin m) ℝ (((D x).restrictScalars ℝ).coprod (C x)).ker := fun x => by
    let : FiniteDimensional ℝ (((D x).restrictScalars ℝ).coprod (C x)).ker := fr x
    exact (finBasis ℝ _).reindex (finCongr
      (UniformStableRanks.real_rank_eq U D C R S hR hS hf x x₀ (hi x)))
  let u : Basis (Fin n) ℂ U := finBasis ℂ U
  let l : ∀ x, Basis (Fin r) ℂ (FiniteComplexStabilizer.complexAugmented U (D x)).ker := fun x => by
    let : FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U (D x)).ker := fk x
    exact (finBasis ℂ _).reindex (finCongr
      (UniformStableRanks.complex_rank_eq U D S hS hf x x₀ (hi x)))
  let w : Basis (Fin s) ℝ W := finBasis ℝ W
  have hcard : Fintype.card (Fin m ⊕ (Fin n × Fin 2)) =
      Fintype.card ((Fin r × Fin 2) ⊕ Fin s) :=
    (finrank_eq_card_basis ((b x₀).prod (ComplexReferenceOrientation.realBasis u))).symm.trans
      ((StableKernelComparison.realComplexEquivalence (D x₀) (C x₀) U (R x₀) (S x₀)
        (hR x₀) (hS x₀)).toLinearEquiv.finrank_eq.trans
        (finrank_eq_card_basis ((ComplexReferenceOrientation.realBasis (l x₀)).prod w)))
  let j := Fintype.equivOfCardEq hcard
  refine ⟨m,n,r,s,b,u,l,w,j,?_⟩
  intro oW
  exact GlobalKernelOrientation.locally_framed D C U R S hR hS b u l w j oW hD hC hf
end IndexTheory.Index.UniformKernelOrientation
#lint- only unusedArguments simpNF synTaut
