import Continuation.SignatureSmoothCupComparison.CupDescent
import Continuation.SignatureIntersectionInertia.Pairing
import Continuation.SignatureSmoothHomology.Restriction

/-! Cohomology restriction preserves cup products and their evaluation on four-classes. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- **Restriction is multiplicative**: it carries the continuous cup product to the smooth one. -/
theorem singularToSmoothCohomology_cup (p q N : ℕ) (hN : p + q = N)
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) p)
    (y : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) q) :
    singularToSmoothCohomology I M N (ssetCohomologyCup _ p q N hN x y) =
      smoothCohomologyCup p q N hN (singularToSmoothCohomology I M p x)
        (singularToSmoothCohomology I M q y) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective p x
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q y
  rw [ssetCohomologyCup_ssetCocycleClass, singularToSmoothCohomology_ssetCocycleClass,
    singularToSmoothCohomology_ssetCocycleClass, singularToSmoothCohomology_ssetCocycleClass,
    smoothCohomologyCup_smoothCocycleClass]
  congr 1
  apply Subtype.ext
  rw [cocycleCup_coe, singularToSmoothCocycle_coe, singularToSmoothCocycle_coe,
    singularToSmoothCocycle_coe, ssetCocycleCup_coe, cupTo_singularToSmoothCochain]

/-- Evaluation of degree-`k` smooth singular cohomology on a homology class `μ`:
`c ↦ ⟨c, μ⟩` (Kronecker pairing). -/
def kroneckerEval {k : ℕ} (μ : smoothSingularHomology I M k) :
    smoothSingularCohomology I M k →ₗ[ℝ] ℝ :=
  LinearMap.applyₗ μ ∘ₗ kroneckerPairing I M k

theorem kroneckerEval_apply {k : ℕ} (μ : smoothSingularHomology I M k)
    (c : smoothSingularCohomology I M k) : kroneckerEval μ c = kroneckerPairing I M k c μ := rfl

/-- The **cup-product pairing** on `H²` against a homology class `μ ∈ H₄`:
`(x, y) ↦ ⟨x ∪ y, μ⟩`. -/
def cupPairing (μ : smoothSingularHomology I M 4) :
    smoothSingularCohomology I M 2 →ₗ[ℝ] smoothSingularCohomology I M 2 →ₗ[ℝ] ℝ :=
  (smoothCohomologyCupTwoTwo (I := I) (M := M)).compr₂ (kroneckerEval μ)

theorem cupPairing_apply (μ : smoothSingularHomology I M 4)
    (x y : smoothSingularCohomology I M 2) :
    cupPairing μ x y = kroneckerPairing I M 4 (smoothCohomologyCupTwoTwo x y) μ := rfl

/-- Restriction carries the continuous cup-product pairing against the image of a smooth class
`μ` to the smooth cup-product pairing against `μ`. -/
theorem singularCupPairing_smoothToSingularHomologyMap (μ : smoothSingularHomology I M 4)
    (x y : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2) :
    singularCupPairing (smoothToSingularHomologyMap 4 μ) x y =
      cupPairing μ (singularToSmoothCohomology I M 2 x) (singularToSmoothCohomology I M 2 y) := by
  change ssetKroneckerPairing _ 4 (ssetCohomologyCup _ 2 2 4 rfl x y)
      (smoothToSingularHomologyMap 4 μ) =
    kroneckerPairing I M 4 (smoothCohomologyCup 2 2 4 rfl (singularToSmoothCohomology I M 2 x)
      (singularToSmoothCohomology I M 2 y)) μ
  rw [← kroneckerPairing_singularToSmoothCohomology, singularToSmoothCohomology_cup]

end IndexTheory.DeRham
