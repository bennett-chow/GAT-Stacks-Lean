import Continuation.SignatureSmoothDualComparison.OrdinaryUCT
import Continuation.SignatureSmoothHomology.Restriction
import Mathlib.LinearAlgebra.Dual.Defs

/-! The restriction to smooth simplices is the transpose of the actual forgetful homology map. -/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- If forgetting smoothness is bijective on homology in degree `k`, then restriction is
bijective on cohomology in degree `k` (universal coefficients on both sides). -/
theorem singularToSmoothCohomology_bijective (k : ℕ)
    (hι : Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k)) :
    Function.Bijective (singularToSmoothCohomology I M k) := by
  let ι := LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := M) k) hι
  let A := ssetKroneckerPairingEquiv (TopCat.toSSet.obj (TopCat.of M)) k
  let B := kroneckerPairingEquiv I M k
  have h : ∀ x, singularToSmoothCohomology I M k x = B.symm (ι.dualMap (A x)) := by
    intro x
    rw [LinearEquiv.eq_symm_apply]
    refine LinearMap.ext fun hh => ?_
    change kroneckerPairing I M k (singularToSmoothCohomology I M k x) hh =
      ssetKroneckerPairing _ k x (smoothToSingularHomologyMap k hh)
    exact kroneckerPairing_singularToSmoothCohomology k x hh
  have hΦ : (singularToSmoothCohomology I M k : _ → _) = B.symm ∘ ι.dualMap ∘ A := funext h
  rw [hΦ]
  exact B.symm.bijective.comp (ι.dualMap.bijective.comp A.bijective)

/-- The restriction isomorphism from continuous to smooth singular cohomology, given that
forgetting smoothness is bijective on homology in that degree. -/
def singularToSmoothCohomologyEquiv (k : ℕ)
    (hι : Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k)) :
    ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k ≃ₗ[ℝ] smoothSingularCohomology I M k :=
  LinearEquiv.ofBijective _ (singularToSmoothCohomology_bijective k hι)

theorem singularToSmoothCohomologyEquiv_apply (k : ℕ)
    (hι : Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k))
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k) :
    singularToSmoothCohomologyEquiv k hι x = singularToSmoothCohomology I M k x :=
  rfl

end IndexTheory.DeRham
