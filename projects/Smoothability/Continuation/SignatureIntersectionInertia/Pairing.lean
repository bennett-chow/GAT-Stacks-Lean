import Continuation.SignatureRealCupDescent.Intersection

/-! The original bilinear cup pairing on ordinary real singular cohomology. -/
noncomputable section
open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u

/-! ### The continuous cup-product pairing and the transfer of the signature -/

section CupPairing

variable (X : SSet.{u}) in
/-- The cup-product pairing on real simplicial `H²` against a homology class `μ ∈ H₄`:
`(x, y) ↦ ⟨x ∪ y, μ⟩`. -/
def ssetCupPairing (μ : (ssetChains X).homology 4) :
    ssetCohomology X 2 →ₗ[ℝ] ssetCohomology X 2 →ₗ[ℝ] ℝ :=
  (ssetCohomologyCup X 2 2 4 rfl).compr₂ (LinearMap.applyₗ μ ∘ₗ ssetKroneckerPairing X 4)

theorem ssetCupPairing_apply {X : SSet.{u}} (μ : (ssetChains X).homology 4)
    (x y : ssetCohomology X 2) :
    ssetCupPairing X μ x y = ssetKroneckerPairing X 4 (ssetCohomologyCup X 2 2 4 rfl x y) μ :=
  rfl

/-- **The cup-product pairing of ordinary (continuous) singular cohomology** of a topological
space `M` with real coefficients, against a class `μ` of Mathlib's singular homology `H₄(M; ℝ)`:
`H²(M; ℝ) × H²(M; ℝ) → ℝ`, `(x, y) ↦ ⟨x ∪ y, μ⟩`. -/
def singularCupPairing {M : Type u} [TopologicalSpace M]
    (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) 4).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of M)) :
    ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2 →ₗ[ℝ]
      ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2 →ₗ[ℝ] ℝ :=
  ssetCupPairing (TopCat.toSSet.obj (TopCat.of M)) μ

end CupPairing

end IndexTheory.DeRham
