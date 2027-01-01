import IndexTheory.SpinCIndex.Applications.IntegralRealSingularComparison
import IndexTheory.DeRham.SingularToSmoothCohomology
import IndexTheory.DeRham.SmoothRelativeHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCochains

/-! The actual integer-to-real coefficient cast evaluated on the same smooth simplices.
The original integral relative kernel maps into Ayush existing smooth relative
cochains, before taking cohomology. No Chern image or index identity is assumed. -/

noncomputable section
open CategoryTheory DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralSmoothCochainMap
universe u

/-- The ordinary integer-to-real cast on the existing lifted integer coefficient carrier. -/
def coefficientReal : integralSingularCoefficients.{u} →ₗ[ℤ] ℝ :=
  (Int.castAddHom ℝ).toIntLinearMap.comp
    (ULift.moduleEquiv : integralSingularCoefficients.{u} ≃ₗ[ℤ] ℤ).toLinearMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The actual original integral cochain evaluated on each smooth simplex, with coefficient cast. -/
def cochainMap (k : ℕ) : integralSingularCochain k M →ₗ[ℤ] SmoothCochain I M k where
  toFun φ σ := coefficientReal (φ (integralSimplexChain k σ.toSingularSimplex))
  map_add' φ ψ := by ext σ; exact map_add coefficientReal _ _
  map_smul' n φ := by ext σ; exact map_smul coefficientReal n _

theorem cochainMap_apply (k : ℕ) (φ : integralSingularCochain k M)
    (σ : SmoothSimplex I M k) :
    cochainMap I k φ σ = coefficientReal (φ (integralSimplexChain k σ.toSingularSimplex)) := rfl

/-- The map uses the same simplex evaluation and smooth restriction as the accepted absolute comparison. -/
theorem cochainMap_eq_singular_restriction (k : ℕ) (φ : integralSingularCochain k M) :
    cochainMap I k φ = singularToSmoothCochain I M k
      (IntegralRealSingularComparison.cochainEquiv k (coefficientReal.comp φ)) := by
  funext σ
  rw [singularToSmoothCochain_apply, IntegralRealSingularComparison.cochainEquiv_apply]
  rfl

/-- Casting coefficients and restricting simplices commutes with the actual coboundary. -/
theorem cochainMap_coboundary (k : ℕ) (φ : integralSingularCochain k M) :
    cochainMap I (k + 1) (integralSingularCoboundary M k (k + 1) φ) =
      smoothCoboundary k (cochainMap I k φ) := by
  rw [cochainMap_eq_singular_restriction, cochainMap_eq_singular_restriction,
    smoothCoboundary_singularToSmoothCochain]
  congr 1
  exact IntegralRealSingularComparison.cochainEquiv_coboundary k (coefficientReal.comp φ)

/-- The original cochain coefficient map commutes with every actual smooth pullback. -/
theorem cochainMap_natural {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
    (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) (φ : integralSingularCochain k N) :
    cochainMap I k (integralSingularCochainPullback k ⟨f,hf.continuous⟩ φ) =
      homCochainPullback f hf k (cochainMap J k φ) := by
  funext σ
  change coefficientReal (φ ((integralSingularChainMap ⟨f,hf.continuous⟩).f k
    (integralSimplexChain k σ.toSingularSimplex))) =
      coefficientReal (φ (integralSimplexChain k (σ.pushforward f hf).toSingularSimplex))
  rw [integralSimplexChain_map, SmoothSimplex.toSingularSimplex_pushforward]
  rfl

/-- Existing relative integral cochains evaluate to zero on every carried smooth simplex. -/
theorem cochainMap_relative_vanishes (A : Set M) (k : ℕ)
    (φ : (integralRelativeCochains A).X k)
    (σ : SmoothSimplex I M k) (hσ : ∀ x, σ.val x ∈ A) :
    cochainMap I k ((integralRelativeCochainInclusion A).f k φ) σ = 0 := by
  have hcar : Set.range (integralSingularSimplexEquiv k M σ.toSingularSimplex) ⊆ A := by
    rintro _ ⟨x,rfl⟩
    change σ.val ((stdSimplexAffHomeomorph k).symm x) ∈ A
    exact hσ _
  have h := congrArg (fun f => f.f k φ)
    (integralRelativeCochainInclusion_comp A)
  have hval := congrArg (fun ψ : integralSingularCochain k A =>
    ψ (integralSimplexChain k
      (integralSingularSimplexRestriction k A σ.toSingularSimplex hcar))) h
  change DFunLike.coe (F := integralSingularCochain k M)
    ((integralRelativeCochainInclusion A).f k φ)
    ((integralSingularChainMap (singularSubspaceInclusion A)).f k
      (integralSimplexChain k (integralSingularSimplexRestriction k A σ.toSingularSimplex hcar))) = 0 at hval
  rw [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion] at hval
  exact (congrArg coefficientReal.{u} hval).trans (map_zero coefficientReal.{u})

/-- Actual integral-relative cochains map into the existing smooth-relative cochains. -/
def relativeCochainMap (A : Set M) (k : ℕ) :
    (integralRelativeCochains A).X k →ₗ[ℤ] relCochains I A k where
  toFun φ := ⟨cochainMap I k ((integralRelativeCochainInclusion A).f k φ),
    fun σ hσ => cochainMap_relative_vanishes I A k φ σ hσ⟩
  map_add' φ ψ := by
    apply Subtype.ext
    exact (congrArg (cochainMap I k)
      (((integralRelativeCochainInclusion A).f k).hom.map_add φ ψ)).trans
      ((cochainMap I k).map_add _ _)
  map_smul' n φ := by
    apply Subtype.ext
    exact (congrArg (cochainMap I k)
      (((integralRelativeCochainInclusion A).f k).hom.map_smul n φ)).trans
      ((cochainMap I k).map_smul n _)

/-- The relative coefficient map has the literal absolute coefficient-map value. -/
theorem relativeCochainMap_val (A : Set M) (k : ℕ)
    (φ : (integralRelativeCochains A).X k) :
    (relativeCochainMap I A k φ).val =
      cochainMap I k ((integralRelativeCochainInclusion A).f k φ) := rfl

/-- The actual relative differentials commute, before taking cohomology. -/
theorem relativeCochainMap_coboundary (A : Set M) (k : ℕ)
    (φ : (integralRelativeCochains A).X k) :
    relativeCochainMap I A (k + 1) ((integralRelativeCochains A).d k (k + 1) φ) =
      relCoboundary A k (relativeCochainMap I A k φ) := by
  apply Subtype.ext
  change cochainMap I (k + 1) ((integralRelativeCochainInclusion A).f (k + 1)
    ((integralRelativeCochains A).d k (k + 1) φ)) =
      smoothCoboundary k (cochainMap I k ((integralRelativeCochainInclusion A).f k φ))
  have h := congrArg (fun f => f φ) ((integralRelativeCochainInclusion A).comm k (k + 1))
  change integralSingularCoboundary M k (k + 1)
    ((integralRelativeCochainInclusion A).f k φ) = _ at h
  exact (congrArg (cochainMap I (k + 1)) h.symm).trans
    (cochainMap_coboundary I k ((integralRelativeCochainInclusion A).f k φ))

end IndexTheory.SpinCIndex.IntegralSmoothCochainMap

