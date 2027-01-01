import IndexTheory.DeRham.SingularSignatureTheorem
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

noncomputable section

open Manifold DifferentialGeometry CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section Restriction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

def singularCupPairingRestrictionIsometry (μ : smoothSingularHomology I M 4) :
    LinearMap.BilinForm.IsometryEquiv
      (singularCupPairing (smoothToSingularHomologyMap 4 μ)) (cupPairing μ) :=
  { singularToSmoothCohomologyEquiv 2
      (smoothToSingularHomologyMap_bijective_of_compactSpace I 2) with
    map_app' := fun a b => (singularCupPairing_smoothToSingularHomologyMap μ a b).symm }

@[simp]
theorem singularCupPairingRestrictionIsometry_apply (μ : smoothSingularHomology I M 4)
    (a : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2) :
    singularCupPairingRestrictionIsometry μ a = singularToSmoothCohomology I M 2 a := rfl

variable [T2Space M]

theorem singularCohomology_two_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    FiniteDimensional ℝ (ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2) := by
  let := smoothSingularCohomology_two_finiteDimensional g o
  exact (singularToSmoothCohomologyEquiv 2
    (smoothToSingularHomologyMap_bijective_of_compactSpace I 2)).symm.finiteDimensional

include I in
theorem singularCupPairing_symm
    (μ : (ssetChains (TopCat.toSSet.obj (TopCat.of M))).homology 4)
    (a b : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2) :
    singularCupPairing μ a b = singularCupPairing μ b a := by
  obtain ⟨μ, rfl⟩ := (smoothToSingularHomologyMap_bijective_of_compactSpace I 4).surjective μ
  rw [singularCupPairing_smoothToSingularHomologyMap,
    singularCupPairing_smoothToSingularHomologyMap, cupPairing_symm]

end Restriction

section FundamentalClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
  (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)

include g in
theorem singularCupPairing_nondegenerate_of_isSmoothFundamentalClass
    {μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4}
    (hμ : IsSmoothFundamentalClass o μ) :
    (singularCupPairing (smoothToSingularHomologyMap 4 μ)).Nondegenerate := by
  let e := singularCupPairingRestrictionIsometry μ
  have h := cupPairing_nondegenerate_of_isSmoothFundamentalClass g o hμ
  constructor
  · intro a ha
    apply e.toLinearEquiv.injective
    rw [map_zero]
    apply h.1 (e a)
    intro b
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective b
    exact (e.map_app' a b).trans (ha b)
  · intro a ha
    apply e.toLinearEquiv.injective
    rw [map_zero]
    apply h.2 (e a)
    intro b
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective b
    exact (e.map_app' b a).trans (ha b)

theorem singularCupPairing_deRhamTopFundamentalClass_nondegenerate :
    (singularCupPairing
      (smoothToSingularHomologyMap 4 (deRhamTopFundamentalClass g o))).Nondegenerate :=
  singularCupPairing_nondegenerate_of_isSmoothFundamentalClass g o
    (isSmoothFundamentalClass_deRhamTopFundamentalClass g o)

end FundamentalClass

end IndexTheory.DeRham
