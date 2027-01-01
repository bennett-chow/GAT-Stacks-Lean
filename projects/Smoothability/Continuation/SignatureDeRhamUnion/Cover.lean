import Continuation.SignatureDeRhamUnion.QuasiIso
import Continuation.SignatureDeRhamMV.Integration

/-! Mayer–Vietoris for bijectivity of the original integration over smooth simplices. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- If two opens cover M and integration is bijective on both and their overlap,
integration is bijective on M in every degree. -/
theorem isDeRhamIso_of_sup_eq_top [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : IsDeRhamIso I U) (hV : IsDeRhamIso I V) (hUV' : IsDeRhamIso I ↥(U ⊓ V)) :
    IsDeRhamIso I M := by
  apply (quasiIso_deRhamCochainHom_iff I).mp
  exact quasiIso_to_full_cochains_of_cover I U V hUV
    (formMVAmbientShortComplex_shortExact I U V hUV) (formMVIntegrationToFull I U V)
    (quasiIso_cochain_biprod_map (deRhamCochainHom I U) (deRhamCochainHom I V)
      ((quasiIso_deRhamCochainHom_iff I).mpr hU) ((quasiIso_deRhamCochainHom_iff I).mpr hV))
    ((quasiIso_deRhamCochainHom_iff I).mpr hUV')

end IndexTheory.DeRham
