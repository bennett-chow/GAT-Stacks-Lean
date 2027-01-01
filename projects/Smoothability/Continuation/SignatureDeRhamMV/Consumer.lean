import Continuation.SignatureDeRhamMV.All

/-! An open cover gives exactness at the ordered pair of native form complexes. -/
noncomputable section
open CategoryTheory IndexTheory.DeRham TopologicalSpace
open scoped Manifold ContDiff
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
example (U V : Opens M) (hUV : U ⊔ V = ⊤) : (formMVAmbientShortComplex I U V).Exact :=
  (formMVAmbientShortComplex_shortExact I U V hUV).exact
