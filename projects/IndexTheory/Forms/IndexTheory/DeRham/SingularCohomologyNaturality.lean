import IndexTheory.DeRham.SSetCohomologyMap
import IndexTheory.DeRham.SingularSignatureTheorem

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

section Restriction

universe u v w u' v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u'} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type v'} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type w} [TopologicalSpace N] [ChartedSpace G N]

theorem singularToSmoothCochain_naturality (f : M → N) (hf : ContMDiff I J ∞ f)
    (k : ℕ) (c : SSetCochain (TopCat.toSSet.obj (TopCat.of N)) k) :
    singularToSmoothCochain I M k
      (ssetCochainPullback (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) k c) =
      smoothPullback f hf k (singularToSmoothCochain J N k c) := rfl

theorem singularToSmoothCohomology_naturality (f : M → N) (hf : ContMDiff I J ∞ f)
    (k : ℕ) (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of N)) k) :
    singularToSmoothCohomology I M k
      (ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) k x) =
      smoothCohomologyMap f hf k (singularToSmoothCohomology J N k x) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  rw [ssetCohomologyPullback_ssetCocycleClass,
    singularToSmoothCohomology_ssetCocycleClass, singularToSmoothCohomology_ssetCocycleClass,
    smoothCohomologyMap_smoothCocycleClass]
  congr 1

end Restriction

section DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

def deRhamSingularEquiv (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k ≃ₗ[ℝ]
      ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k :=
  (deRhamEquiv I k).trans (singularToSmoothCohomologyEquiv k
    (smoothToSingularHomologyMap_bijective_of_compactSpace I k)).symm

@[simp]
theorem singularToSmoothCohomology_deRhamSingularEquiv (k : ℕ)
    (x : deRhamCohomology (IM := I) (M := M) k) :
    singularToSmoothCohomology I M k (deRhamSingularEquiv I k x) = deRhamHom k x := by
  exact (singularToSmoothCohomologyEquiv k
    (smoothToSingularHomologyMap_bijective_of_compactSpace I k)).apply_symm_apply _

@[simp]
theorem deRhamHom_deRhamSingularEquiv_symm (k : ℕ)
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k) :
    deRhamHom k ((deRhamSingularEquiv I k).symm x) = singularToSmoothCohomology I M k x := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (singularToSmoothCohomology_deRhamSingularEquiv I k ((deRhamSingularEquiv I k).symm x)).symm

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [CompactSpace N] [T2Space N]

theorem deRhamSingularEquiv_naturality (f : M → N) (hf : ContMDiff I J ∞ f)
    (k : ℕ) (x : deRhamCohomology (IM := J) (M := N) k) :
    deRhamSingularEquiv I k (pullbackCohomologyMap f hf k x) =
      ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) k
        (deRhamSingularEquiv J k x) := by
  apply (singularToSmoothCohomology_bijective k
    (smoothToSingularHomologyMap_bijective_of_compactSpace I k)).injective
  rw [singularToSmoothCohomology_deRhamSingularEquiv,
    singularToSmoothCohomology_naturality f hf k,
    singularToSmoothCohomology_deRhamSingularEquiv, deRhamHom_pullbackCohomologyMap]

end DeRham

end IndexTheory.DeRham
