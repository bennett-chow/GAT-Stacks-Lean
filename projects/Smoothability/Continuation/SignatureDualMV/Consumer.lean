import Continuation.SignatureDualMV.All

/-! For a cover, restriction to small cochains induces a bijection on fourth cohomology. -/
noncomputable section
open CategoryTheory IndexTheory.DeRham TopologicalSpace
open scoped Manifold
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
example (U V : Opens M) (hU : U ⊔ V = ⊤) :
    Function.Bijective (HomologicalComplex.homologyMap
      (smoothMVFullToSmallCochainSequence I U V).τ₁ 4) := by
  have := quasiIso_smoothMVFullToSmallCochainSequence_τ₁ I U V hU
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
