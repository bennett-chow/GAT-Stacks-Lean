import Continuation.SignatureSmoothNaturality.HomologyMap

/-! Pushforward of the original smooth chains as a morphism of complexes. -/

noncomputable section
open Manifold TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]

/-- Pushforward along a smooth map, as a map of chain complexes. -/
def smoothChainHom (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothChainComplex I M ⟶ smoothChainComplex J N where
  f k := ModuleCat.ofHom (smoothChainMap f hf k)
  comm' i j hij := by
    have hj : j + 1 = i := hij
    subst hj
    rw [smoothChainComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact smoothBoundary_smoothChainMap f hf j c

end IndexTheory.DeRham
