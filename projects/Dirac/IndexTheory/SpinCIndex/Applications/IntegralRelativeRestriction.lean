import IndexTheory.SpinCIndex.Applications.IntegralSmoothRelativeSimplex
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldCompactHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty

/-!
# Original relative restrictions and local determination

Restricting the coefficient-one integral relative simplex to a larger carried
subset retains the same simplex. Absolute-to-relative maps commute with these
actual restrictions. On a compact manifold, equality of all point-local
restrictions determines an absolute class in degrees at least the dimension.
No orientation, analytic integration or index result is an input.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralRelativeRestriction
open IntegralSmoothRelativeSimplex

universe u
section Restriction
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

theorem integralSmoothRelativeClass_mono (n : ℕ) {A B : Set M} (hAB : A ⊆ B)
    (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    integralRelativeHomologyMap (n + 1) (ContinuousMap.id M) hAB
      (integralSmoothRelativeClass (I := I) (M := M) n A σ hσ) =
        integralSmoothRelativeClass (I := I) (M := M) n B σ (fun i x => hAB (hσ i x)) := by
  change HomologicalComplex.homologyMap (integralRelativeChainMap (ContinuousMap.id M) hAB) (n + 1)
    (moduleHomologyClass ((integralRelativeChains A).sc (n + 1)) _) = _
  erw [moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map
    (integralRelativeChainMap (ContinuousMap.id M) hAB))]
  apply congrArg (moduleHomologyClass ((integralRelativeChains B).sc (n + 1)))
  apply Subtype.ext
  have h := (integralRelativeSequenceMap (ContinuousMap.id M) hAB).comm₂₃
  change integralSingularChainMap (ContinuousMap.id M) ≫ (integralRelativeChainSequence B).g =
    (integralRelativeChainSequence A).g ≫ integralRelativeChainMap (ContinuousMap.id M) hAB at h
  erw [integralSingularChainMap_id, Category.id_comp] at h
  exact (congrArg (fun k => k.f (n + 1)
    (integralSimplexChain (n + 1) σ.toSingularSimplex)) h).symm

end Restriction
section Absolute
variable {X : Type u} [TopologicalSpace X]

theorem integralAbsoluteToRelative_mono_apply (n : ℕ) {A B : Set X} (hAB : A ⊆ B)
    (u : integralSingularHomology n X) :
    integralRelativeHomologyMap n (ContinuousMap.id X) hAB (integralAbsoluteToRelative n A u) =
      integralAbsoluteToRelative n B u := by
  have h := LinearMap.congr_fun (integralAbsoluteToRelative_natural n (ContinuousMap.id X) hAB) u
  simpa only [LinearMap.comp_apply, integralSingularHomologyMap_id, LinearMap.id_apply] using h.symm

theorem integralAbsolute_eq_of_local_restrictions
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space X] [ChartedSpace E X] [CompactSpace X]
    (n : ℕ) (hn : Module.finrank ℝ E ≤ n) (u v : integralSingularHomology n X)
    (h : ∀ x, integralAbsoluteToRelative n ({x}ᶜ : Set X) u =
      integralAbsoluteToRelative n ({x}ᶜ : Set X) v) : u = v := by
  have he := integralRelativeHomology_eq_of_local_restrictions (E := E) n hn
    (Set.univ : Set X) isCompact_univ
    (integralAbsoluteToRelative n (Set.univ : Set X)ᶜ u)
    (integralAbsoluteToRelative n (Set.univ : Set X)ᶜ v) (fun x _ => by
      rw [integralAbsoluteToRelative_mono_apply, integralAbsoluteToRelative_mono_apply]
      exact h x)
  have hbij : Function.Bijective (integralAbsoluteToRelative n (Set.univ : Set X)ᶜ) := by
    rw [Set.compl_univ]
    exact (integralAbsoluteToRelativeEmptyEquiv n X).bijective
  exact hbij.injective he
end Absolute

end IndexTheory.SpinCIndex.IntegralRelativeRestriction
