import Continuation.SignatureSmoothNaturality.All

/-! Evaluation after smooth pullback agrees with ordinary evaluation after forgetting the cycle. -/
noncomputable section
open Manifold CategoryTheory IndexTheory.DeRham
open scoped Manifold ContDiff Simplicial
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H N]

example (f : M → N) (hf : ContMDiff I I ∞ f) (k : ℕ)
    (a : ssetCohomology (TopCat.toSSet.obj (TopCat.of N)) k) (z : smoothSingularHomology I M k) :
    kroneckerPairing I M k (homCohomologyMap f hf k (singularToSmoothCohomology I N k a)) z =
      ssetKroneckerPairing _ k
        (ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))))
          k a) (smoothToSingularHomologyMap k z) := by
  rw [← singularToSmoothCohomology_natural, kroneckerPairing_singularToSmoothCohomology]
