import Continuation.SignatureSmoothCupComparison.Pairing
import Continuation.SignatureSmoothDualComparison.Global
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-! The cup pairings on an ordinary four-class and its canonical smooth lift. -/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The smooth lift of any specified ordinary four-class gives the same value on the restrictions
of any two ordinary degree-two classes. -/
theorem singularCupPairing_eq_cupPairing_smoothLift
    (μ : (ssetChains (TopCat.toSSet.obj (TopCat.of M))).homology 4)
    (x y : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2) :
    singularCupPairing μ x y =
      cupPairing ((smoothToSingularHomologyEquiv I (M := M) 4).symm μ)
        (singularToSmoothCohomology I M 2 x) (singularToSmoothCohomology I M 2 y) := by
  let e := smoothToSingularHomologyEquiv I (M := M) 4
  have he : smoothToSingularHomologyMap 4 (e.symm μ) = μ := e.apply_symm_apply μ
  have h := singularCupPairing_smoothToSingularHomologyMap (e.symm μ) x y
  rw [he] at h
  exact h

/-- Ordinary-to-smooth restriction is an isometry for the cup pairings evaluated on the same
four-class and its canonical smooth lift. -/
def singularToSmoothCupIsometry
    (μ : (ssetChains (TopCat.toSSet.obj (TopCat.of M))).homology 4) :
    LinearMap.BilinForm.IsometryEquiv (singularCupPairing μ)
      (cupPairing ((smoothToSingularHomologyEquiv I (M := M) 4).symm μ)) where
  toLinearEquiv := singularToSmoothCohomologyEquiv 2 (smoothToSingularHomologyMap_bijective I M 2)
  map_app' x y := (singularCupPairing_eq_cupPairing_smoothLift I μ x y).symm

@[simp] theorem singularToSmoothCupIsometry_apply
    (μ : (ssetChains (TopCat.toSSet.obj (TopCat.of M))).homology 4)
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2) :
    singularToSmoothCupIsometry I μ x = singularToSmoothCohomology I M 2 x := rfl

end IndexTheory.DeRham
