import Continuation.SignatureSmoothDualComplex.All

/-! Restriction to the actual small-chain dual computes degree two for all open covers. -/
noncomputable section
open CategoryTheory IndexTheory.DeRham
open scoped Manifold ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

example {ι : Type} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    Function.Bijective (HomologicalComplex.homologyMap
      (smoothCochainRestrictToSmallDual I M U) 2) := by
  have := quasiIso_smoothCochainRestrictToSmallDual I M U hU hcover
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
