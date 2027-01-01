import Continuation.SignatureOrientedSimplex.Restriction
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts

/-!
# Naturality of the original integral relative simplex

The actual map of pairs carries the coefficient-one integral class of a
smooth simplex to the class of its actual pushforward, with all faces and
signs retained. No coefficient change or analytic normalization is used.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralRelativeSimplexMap
open IntegralSmoothRelativeSimplex
universe u
variable {E H F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace K N]

theorem integralSmoothRelativeClass_map (n : ℕ) {A : Set M} {B : Set N}
    (f : M → N) (hf : ContMDiff I J ∞ f) (hfAB : MapsTo f A B)
    (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    integralRelativeHomologyMap (n + 1) (⟨f, hf.continuous⟩ : C(M, N)) hfAB
      (integralSmoothRelativeClass (I := I) (M := M) n A σ hσ) =
        integralSmoothRelativeClass (I := J) (M := N) n B (σ.pushforward f hf)
          (fun i x => hfAB (hσ i x)) := by
  change HomologicalComplex.homologyMap
    (integralRelativeChainMap (⟨f, hf.continuous⟩ : C(M, N)) hfAB) (n + 1)
    (moduleHomologyClass ((integralRelativeChains A).sc (n + 1)) _) = _
  erw [moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map
    (integralRelativeChainMap (⟨f, hf.continuous⟩ : C(M, N)) hfAB))]
  apply congrArg (moduleHomologyClass ((integralRelativeChains B).sc (n + 1)))
  apply Subtype.ext
  have h := (integralRelativeSequenceMap (⟨f, hf.continuous⟩ : C(M, N)) hfAB).comm₂₃
  have he := congrArg (fun k => k.f (n + 1)
    (integralSimplexChain (n + 1) σ.toSingularSimplex)) h
  change ((integralRelativeChainSequence B).g.f (n + 1))
    ((integralSingularChainMap (⟨f, hf.continuous⟩ : C(M, N))).f (n + 1)
      (integralSimplexChain (n + 1) σ.toSingularSimplex)) = _ at he
  rw [integralSimplexChain_map] at he
  exact he.symm


private theorem localMap_faces_avoid (n : ℕ) (e : OpenPartialHomeomorph M N)
    (σ : SmoothSimplex I M (n + 1)) (τ : SmoothSimplex J N (n + 1))
    (hsource : ∀ t, σ.1 t ∈ e.source) (hστ : ∀ t, τ.1 t = e (σ.1 t))
    (x : M) (hx : x ∈ e.source)
    (hσ : ∀ (i : Fin (n + 2)) t, (σ.face i).1 t ∈ ({x}ᶜ : Set M)) :
    ∀ (i : Fin (n + 2)) t, (τ.face i).1 t ∈ ({e x}ᶜ : Set N) := by
  intro i t h
  apply hσ i t
  apply e.injOn (hsource _) hx
  exact (hστ _).symm.trans h

theorem integralSmoothRelativeClass_localMap [T1Space M] [T1Space N]
    (n : ℕ) (e : OpenPartialHomeomorph M N) (he : ContMDiffOn I J ∞ e e.source)
    (σ : SmoothSimplex I M (n + 1)) (τ : SmoothSimplex J N (n + 1))
    (hsource : ∀ t, σ.1 t ∈ e.source) (hστ : ∀ t, τ.1 t = e (σ.1 t))
    (x : M) (hx : x ∈ e.source)
    (hσ : ∀ (i : Fin (n + 2)) t, (σ.face i).1 t ∈ ({x}ᶜ : Set M)) :
    (integralLocalHomologyOpenPartialHomeomorphIso (n + 1) e x hx).hom.hom
      (integralSmoothRelativeClass (I := I) n ({x}ᶜ : Set M) σ hσ) =
      integralSmoothRelativeClass (I := J) n ({e x}ᶜ : Set N) τ
        (localMap_faces_avoid n e σ τ hsource hστ x hx hσ) := by
  let U : Opens M := ⟨e.source, e.open_source⟩
  let σU : SmoothSimplex I U (n + 1) := σ.restrict U hsource
  let a : U := ⟨x, hx⟩
  have hσU : ∀ (i : Fin (n + 2)) t, (σU.face i).1 t ∈ ({a}ᶜ : Set U) := by
    intro i t h
    exact hσ i t (congrArg Subtype.val h)
  let z := integralSmoothRelativeClass (I := I) n ({a}ᶜ : Set U) σU hσU
  have hinc := integralSmoothRelativeClass_map n (Subtype.val : U → M)
    contMDiff_subtype_val (neighborhoodPointComplement_mapsTo x e.source hx) σU hσU
  have hσinc : σU.pushforward (Subtype.val : U → M) contMDiff_subtype_val = σ := by
    apply SmoothSimplex.ext
    intro t
    rfl
  have hinc' :
      (integralLocalHomologyNeighborhoodIso (n + 1) x e.source e.open_source hx).hom.hom z =
      integralSmoothRelativeClass (I := I) n ({x}ᶜ : Set M) σ hσ := by
    erw [integralLocalHomologyNeighborhoodIso_hom]
    change integralRelativeHomologyMap (n + 1)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) _ z = _
    simp only [hσinc] at hinc
    exact hinc
  rw [← hinc']
  have hn := LinearMap.congr_fun
    (integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood (n + 1)
      e x e.source e.open_source hx Subset.rfl) z
  change (integralLocalHomologyOpenPartialHomeomorphIso (n + 1) e x hx).hom.hom
    ((integralLocalHomologyNeighborhoodIso (n + 1) x e.source e.open_source hx).hom.hom z) = _ at hn
  rw [hn]
  have hf : ContMDiff I J ∞ (fun y : U => e y) :=
    he.comp_contMDiff contMDiff_subtype_val (fun y => y.property)
  have hfA : MapsTo (fun y : U => e y) ({a}ᶜ : Set U) ({e x}ᶜ : Set N) := by
    intro y hy h
    exact hy (Subtype.ext (e.injOn y.property hx h))
  have hmap := integralSmoothRelativeClass_map n (fun y : U => e y) hf hfA σU hσU
  have hσmap : σU.pushforward (fun y : U => e y) hf = τ := by
    apply SmoothSimplex.ext
    intro t
    exact (hστ t).symm
  change integralRelativeHomologyMap (n + 1)
    (⟨(fun y : U => e y), hf.continuous⟩ : C(U, N)) hfA z = _
  simp only [hσmap] at hmap
  exact hmap

end IndexTheory.SpinCIndex.IntegralRelativeSimplexMap
