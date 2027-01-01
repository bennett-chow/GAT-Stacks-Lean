import Continuation.DeterminantComparison.Integration.SimplexIntegral
import Continuation.DeterminantComparison.IntegrationNonzero

/-! Consumers of actual simplex Stokes and of the induced map on original cohomology. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory.DeRham
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {k : ℕ}

example (α : DifferentialForm I M k) (σ : SmoothSimplex I M (k + 1)) :
    integralSimplex (exteriorDerivative α) σ =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * integralSimplex α (σ.face i) :=
  integralSimplex_exteriorDerivative α σ

example (α : DifferentialForm I M k) :
    deRhamCochainMap (k + 1) (exteriorDerivative α) =
      smoothCoboundary k (deRhamCochainMap k α) :=
  deRhamCochainMap_exteriorDerivative k α

example (η : DifferentialForm I M k) (hη : exteriorDerivative η = 0) :
    deRhamHom k (closedFormToDeRham k ⟨η, LinearMap.mem_ker.2 hη⟩) =
      smoothCocycleClass k ⟨deRhamCochainMap k η, by
        rw [LinearMap.mem_ker, ← deRhamCochainMap_exteriorDerivative, hη, map_zero]⟩ :=
  deRhamHom_mk k η hη

example : deRhamHom (I := 𝓘(ℝ, ℝ)) (M := ℝ) 0 ≠ 0 :=
  Smoothability.DeterminantComparison.NonzeroConsumer.deRhamHom_zero_degree_ne_zero
