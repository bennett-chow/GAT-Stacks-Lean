import Continuation.SignatureSmoothDualComplex.ComplexIso
import Continuation.SignatureSmoothMayerVietoris.ChainHom
import Continuation.SignatureDeRhamComplex.IntegrationNaturality

/-! The duality comparison intertwines original smooth pullback and chain pushforward. -/
noncomputable section
open CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {H G : Type v} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]

/-- The genuine cochain pullback corresponds to precomposition with the genuine chain map. -/
theorem smoothCochainDualComplexIso_naturality (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothCochainPullbackHom f hf ≫ (smoothCochainDualComplexIso I M).hom =
      (smoothCochainDualComplexIso J N).hom ≫
        (TauCeti.ChainComplex.linearYonedaFunctor ℝ (ModuleCat.of ℝ ℝ)).map
          (smoothChainHom f hf).op := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  change SmoothCochain J N k at g
  change ModuleCat.ofHom (X := ModuleCat.of ℝ (SmoothChain I M k)) (Y := ModuleCat.of ℝ ℝ)
      (kroneckerChain I M k (homCochainPullback f hf k g)) =
    ModuleCat.ofHom (smoothChainMap f hf k) ≫ ModuleCat.ofHom (kroneckerChain J N k g)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact kroneckerChain_smoothCochainPullback f hf k g z

end IndexTheory.DeRham
