import Continuation.SignatureSmoothHomology.All

/-! The kernel of restriction consists of ordinary classes annihilating all smooth cycles. -/
noncomputable section
open Manifold CategoryTheory IndexTheory.DeRham
open scoped Manifold ContDiff Simplicial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

example (k : ℕ) (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k) :
    singularToSmoothCohomology I M k x = 0 ↔
      ∀ h : smoothSingularHomology I M k,
        ssetKroneckerPairing _ k x (smoothToSingularHomologyMap k h) = 0 := by
  rw [eq_zero_iff_kroneckerPairing_eq_zero]
  exact forall_congr' fun h => by rw [kroneckerPairing_singularToSmoothCohomology]
