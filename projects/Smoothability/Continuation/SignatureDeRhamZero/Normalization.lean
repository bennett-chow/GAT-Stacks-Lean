import Continuation.SignatureUnifiedDeRham.IntegrationNonzero
import Continuation.SignatureDeRhamComplex.Classes
import Continuation.SignatureSmoothContractible.PointComparison
import TauCeti.Geometry.Manifold.DeRham.DegreeZero

/-! Integration of degree-zero forms on the original simplices and coefficient-one point classes. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open Smoothability.DeterminantComparison.NonzeroConsumer
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The integral of a zero-form over a smooth zero-simplex is its value at the simplex point. -/
theorem integralSimplex_zero (α : DifferentialForm I M 0) (σ : SmoothSimplex I M 0) :
    integralSimplex α σ = α (σ.1 ⟨0, zero_mem_stdSimplexAff 0⟩) 0 := by
  rw [integralSimplex, integralStd_zero]
  calc
    _ = α (σ.extension 0) 0 := congrArg (α (σ.extension 0)) (Subsingleton.elim _ _)
    _ = α (σ.1 ⟨0, zero_mem_stdSimplexAff 0⟩) 0 := by
      let v : stdSimplexAff 0 := ⟨0, zero_mem_stdSimplexAff 0⟩
      exact congrArg (fun x : M => α x (0 : Fin 0 → TangentSpace I x)) (σ.extension_apply v)

variable [BoundarylessManifold I M]

/-- The original integration homomorphism pairs a closed zero-form with a positive unit point
cycle by evaluating the form at that point. -/
theorem kroneckerPairing_deRhamHom_zero_mk (α : DifferentialForm I M 0)
    (hα : exteriorDerivative α = 0) (p : M) :
    kroneckerPairing I M 0 (deRhamHom 0 (closedFormToDeRham 0 ⟨α, LinearMap.mem_ker.2 hα⟩))
      (smoothPointClass p) = α p 0 := by
  rw [deRhamHom_mk 0 α hα, kroneckerPairing_smoothPointClass]
  exact integralSimplex_zero α (SmoothSimplex.const p 0)

/-- On every degree-zero class, evaluation on a point agrees with the corresponding
locally constant function. -/
theorem kroneckerPairing_deRhamHom_zero (x : deRhamCohomology (IM := I) (M := M) 0) (p : M) :
    kroneckerPairing I M 0 (deRhamHom 0 x) (smoothPointClass p) =
      TauCeti.deRhamCohomologyZeroEquiv I M (deRhamCohomologyEquivSmoothForm I M 0 x) p := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 0 x
  rw [deRhamCohomologyEquivSmoothForm_closedFormToDeRham, TauCeti.deRhamCohomologyZeroEquiv_mk]
  exact kroneckerPairing_deRhamHom_zero_mk α.1 (LinearMap.mem_ker.mp α.2) p

/-- The original constant-one form on the real line pairs to positive one at every point. -/
theorem kroneckerPairing_deRhamHom_oneZeroForm (p : ℝ) :
    kroneckerPairing 𝓘(ℝ, ℝ) ℝ 0 (deRhamHom 0 (closedFormToDeRham 0
      ⟨oneZeroForm, LinearMap.mem_ker.2 oneZeroForm_closed⟩))
      (smoothPointClass p) = 1 :=
  kroneckerPairing_deRhamHom_zero_mk _ oneZeroForm_closed p

end IndexTheory.DeRham
