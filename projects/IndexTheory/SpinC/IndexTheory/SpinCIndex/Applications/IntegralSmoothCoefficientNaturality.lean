import IndexTheory.SpinCIndex.Applications.IntegralSmoothCohomologyMap
import IndexTheory.SpinCIndex.Applications.IntegralRealSmoothComparison4

/-! Naturality of the literal integral-to-smooth coefficient maps, and exact
agreement in degree two with the existing public integralRealSmoothMap.
No finiteness, orientation, fundamental class or index premise is used. -/

noncomputable section
open CategoryTheory DifferentialGeometry.Topology IndexTheory.DeRham TensorProduct
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralSmoothCoefficientNaturality
open IntegralSmoothCochainMap IntegralSmoothCohomologyMap
universe u v w
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type w} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N]

/-- The actual original relative cochain map commutes with every smooth map of pairs. -/
theorem relativeCochainMap_natural (A : Set M) (B : Set N) (f : M → N)
    (hf : ContMDiff I J ∞ f) (hAB : Set.MapsTo f A B) (k : ℕ)
    (φ : (integralRelativeCochains B).X k) :
    relativeCochainMap I A k
      ((integralRelativeCochainMap ⟨f,hf.continuous⟩ hAB).f k φ) =
      relCochainPullback f hf hAB k (relativeCochainMap J B k φ) := by
  apply Subtype.ext
  have h := congrArg (fun h => h.f k φ)
    (integralRelativeCochainMap_inclusion ⟨f,hf.continuous⟩ hAB)
  change (integralRelativeCochainInclusion A).f k
    ((integralRelativeCochainMap ⟨f,hf.continuous⟩ hAB).f k φ) =
      integralSingularCochainPullback k ⟨f,hf.continuous⟩
        ((integralRelativeCochainInclusion B).f k φ) at h
  exact (congrArg (cochainMap I k) h).trans
    (cochainMap_natural I f hf k ((integralRelativeCochainInclusion B).f k φ))

/-- Canonical relative coefficient change commutes with the same maps of pairs. -/
theorem relativeMap_natural (A : Set M) (B : Set N) (f : M → N)
    (hf : ContMDiff I J ∞ f) (hAB : Set.MapsTo f A B) (k : ℕ)
    (a : integralRelativeCohomology k B) :
    relativeMap I A k (integralRelativeCohomologyMap k ⟨f,hf.continuous⟩ hAB a) =
      relCohomologyMap f hf hAB k (relativeMap J B k a) := by
  obtain ⟨φ,rfl⟩ := moduleHomologyClass_surjective ((integralRelativeCochains B).sc k) a
  change relativeMap I A k (HomologicalComplex.homologyMap
    (integralRelativeCochainMap ⟨f,hf.continuous⟩ hAB) k _) = _
  erw [moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor _ _ k).map
      (integralRelativeCochainMap ⟨f,hf.continuous⟩ hAB))]
  rw [relativeMap_class, relativeMap_class, relCohomologyMap_relCocycleClass]
  congr 1
  apply Subtype.ext
  exact relativeCochainMap_natural A B f hf hAB k φ.val

/-- Canonical absolute coefficient change commutes with the actual smooth pullback. -/
theorem absoluteMap_natural (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (a : integralSingularCohomology k N) :
    absoluteMap I k (integralSingularCohomologyMap k ⟨f,hf.continuous⟩ a) =
      smoothCohomologyPullback f hf k (absoluteMap J k a) := by
  obtain ⟨φ,rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains N).sc k) a
  change absoluteMap I k (HomologicalComplex.homologyMap
    (integralSingularCochainMap ⟨f,hf.continuous⟩) k _) = _
  erw [moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor _ _ k).map
      (integralSingularCochainMap ⟨f,hf.continuous⟩))]
  rw [absoluteMap_class, absoluteMap_class, smoothCohomologyPullback_smoothCocycleClass]
  congr 1
  apply Subtype.ext
  exact cochainMap_natural I f hf k φ.val

/-- In degree two the new literal cochain map is EXACTLY the already accepted public coefficient map. -/
theorem absoluteMap_two_eq_existing (a : IndexTheory.Donaldson.IntegralH2 M) :
    absoluteMap I 2 a =
      IntegralRealSmoothComparison4.integralRealSmoothMap I (1 ⊗ₜ[ℤ] a) := by
  obtain ⟨φ,rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains M).sc 2) a
  rw [absoluteMap_class, IntegralRealSmoothComparison4.integralRealSmoothMap_class]
  congr 1
  apply Subtype.ext
  funext σ
  change cochainMap I 2 φ.val σ =
    (IntegralRealSingularComparison.realDualToSingularCocycle
      (IntegralRealCochainMap.realCoefficientCocycleTwo φ)).val σ.toSingularSimplex
  rw [IntegralRealSingularComparison.realDualToSingularCocycle_apply]
  rfl

end IndexTheory.SpinCIndex.IntegralSmoothCoefficientNaturality
