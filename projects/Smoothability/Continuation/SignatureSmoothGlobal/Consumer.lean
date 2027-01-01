import Continuation.SignatureSmoothGlobal.All

/-! Every ordinary real degree-four class has a unique smooth preimage under forgetting. -/
noncomputable section
open IndexTheory.DeRham AlgebraicTopology
open scoped Manifold ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

example (u : (((singularHomologyFunctor (ModuleCat.{0} ℝ) 4).obj
    (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of M))) :
    ∃! v : smoothSingularHomology I M 4, smoothToSingularHomologyMap 4 v = u := by
  let e := smoothToSingularHomologyEquiv (I := I) (M := M) 4
  exact ⟨e.symm u, e.apply_symm_apply u,
    fun v hv => e.injective (hv.trans (e.apply_symm_apply u).symm)⟩
