import Continuation.SignatureDeRhamUnion.All

/-! Degree-two integration on the union of two de Rham opens. -/
noncomputable section
open Manifold DifferentialGeometry.DifferentialForm IndexTheory.DeRham TopologicalSpace
open scoped Manifold ContDiff
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

example (U V : Opens M) (hU : IsDeRhamIso I U) (hV : IsDeRhamIso I V)
    (hUV : IsDeRhamIso I ↥(U ⊓ V)) :
    Function.Bijective (deRhamHom (I := I) (M := ↥(U ⊔ V)) 2) :=
  isDeRhamIso_sup I U V hU hV hUV 2
