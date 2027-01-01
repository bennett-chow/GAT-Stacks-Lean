import IndexTheory.Index.MixedRadiusPhaseTransition
import IndexTheory.Index.FixedFiniteDimensionalModel

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhaseIndexProductModel
open scoped ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The SAME phase index determines the tangential-plus-radius product model.
Nonnegativity of the literal finite kernel rank proves k≥1 internally. -/
theorem index_product_dimension (k : ℤ)
    (hk : (Module.finrank ℝ X : ℤ)=2*k-1) :
    Module.finrank ℝ X=Module.finrank ℝ (EuclideanSpace ℝ (Fin (2*k-2).toNat) × ℝ) ∧ 1≤k := by
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
  have hn : 0≤(Module.finrank ℝ X : ℤ) := Int.natCast_nonneg _
  constructor <;> omega

/-- Bounded coordinates retain the original source norm and use the SAME
ambient model as a boundary kernel of dimension 2k−2 together with radius. -/
def coordinatesOfIndex [FiniteDimensional ℝ X] (k : ℤ)
    (hk : (Module.finrank ℝ X : ℤ)=2*k-1) :
    X ≃L[ℝ] (EuclideanSpace ℝ (Fin (2*k-2).toNat) × ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (index_product_dimension k hk).1

section ActualPhase
open MixedRadiusPhaseTransition RegularPhaseSlice
variable {A E F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Literal derivative agreement for the actual full zero equation and phase. -/
theorem interiorEquation_fderiv (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (x : A × E)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (interiorEquation f ℓ) x=(fderiv ℝ f x).prod (phaseFunctional ℓ) :=
  (hf.hasFDerivAt.prodMk (phaseFunctional ℓ).hasFDerivAt).fderiv

/-- Actual interior phase kernels use the SAME product model as the actual
boundary construction. Only the genuine phase index identity is supplied. -/
theorem exists_actual_interior_coordinates (f : A × E → F) (ℓ : E →L[ℂ] ℂ)
    (x : A × E) (hf : DifferentiableAt ℝ f x)
    [FiniteDimensional ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker]
    (k : ℤ) (hk : (Module.finrank ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker : ℤ)=2*k-1) :
    Nonempty ((fderiv ℝ (interiorEquation f ℓ) x).ker ≃L[ℝ]
      (EuclideanSpace ℝ (Fin (2*k-2).toNat) × ℝ)) ∧ 1≤k := by
  rw [interiorEquation_fderiv f ℓ x hf]
  exact ⟨⟨coordinatesOfIndex k hk⟩,(index_product_dimension k hk).2⟩

end ActualPhase
end IndexTheory.Index.PhaseIndexProductModel
#lint- only unusedArguments simpNF synTaut
