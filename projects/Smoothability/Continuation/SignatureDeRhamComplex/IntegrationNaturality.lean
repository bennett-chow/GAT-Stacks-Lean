import Continuation.SignatureDeRhamComplex.Classes
import Continuation.SignatureDeRhamComplex.Integration
import Continuation.SignatureDeRhamComplex.Pullback
import Continuation.SignatureSmoothNaturality.CohomologyMap
import Continuation.SignatureSmoothNaturality.OpenSimplex

/-! Naturality of the original simplex integration cochain and cohomology maps. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {m k : ℕ}

/-- The chain rule for the model pullback: pulling back `f^* α` along `σ` is pulling back `α`
along `f ∘ σ`. -/
theorem pullbackModel_pullback_apply (α : DifferentialForm J N k) {f : M → N}
    (hf : ContMDiff I J ∞ f) {σ : (Fin m → ℝ) → M} {x : Fin m → ℝ}
    (hσ : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) I σ x) :
    pullbackModel (pullback f hf α) σ x = pullbackModel α (f ∘ σ) x := by
  have hd := mfderiv_comp x ((hf (σ x)).mdifferentiableAt (by simp)) hσ
  change ((α (f (σ x))).compContinuousLinearMap (mfderiv I J f (σ x))).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Fin m → ℝ) I σ x) =
    (α (f (σ x))).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin m → ℝ) J (f ∘ σ) x)
  rw [hd]
  ext v
  rfl

/-- Naturality of integration: `∫_σ f^* α = ∫_{f ∘ σ} α`. -/
theorem integralSimplex_pullback (α : DifferentialForm J N k) {f : M → N}
    (hf : ContMDiff I J ∞ f) (σ : SmoothSimplex I M k) :
    integralSimplex (pullback f hf α) σ = integralSimplex α (σ.pushforward f hf) := by
  rw [← integralStd_pullbackModel_eq_integralSimplex α (σ.pushforward f hf)
    (σ' := f ∘ σ.extension) fun x => congrArg f (σ.extension_apply x)]
  unfold integralSimplex
  exact integralStd_congr fun x hx => pullbackModel_pullback_apply α hf
    ((σ.contMDiffOn_extension.contMDiffAt (σ.isOpen_extensionDomain.mem_nhds
      (σ.stdSimplexAff_subset_extensionDomain hx))).mdifferentiableAt (by simp))

/-- The de Rham cochain map commutes with pullbacks, at the level of cochains. -/
theorem deRhamCochainMap_pullback {f : M → N} (hf : ContMDiff I J ∞ f) (k : ℕ)
    (α : DifferentialForm J N k) :
    deRhamCochainMap k (pullback f hf α) = fun σ => deRhamCochainMap k α (σ.pushforward f hf) :=
  funext fun σ => integralSimplex_pullback α hf σ

/-- Integration on an open submanifold computes the ambient integral for a simplex in the open. -/
theorem integralSimplex_pullback_inclusion (U : TopologicalSpace.Opens M)
    (α : DifferentialForm I M k) (σ : SmoothSimplex I M k) (hσ : ∀ x, σ.1 x ∈ U) :
    integralSimplex (pullback (Subtype.val : U → M) contMDiff_subtype_val α) (σ.restrict U hσ) =
      integralSimplex α σ := by
  exact (integralSimplex_pullback α contMDiff_subtype_val (σ.restrict U hσ)).trans
    (congrArg (integralSimplex α) (σ.toAmbient_restrict hσ))

end Integration

universe u v w

section Pullback

variable {E F : Type u} {H G : Type v} {M N : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]

/-- The previously constructed pullback of smooth singular cochains, bundled on complexes. -/
def smoothCochainPullbackHom (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothCochainComplex J N ⟶ smoothCochainComplex I M where
  f k := ModuleCat.ofHom (homCochainPullback f hf k)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    simp only [smoothCochainComplex_d]
    exact smoothCoboundary_homCochainPullback f hf i c

/-- The existing pullback on smooth singular cohomology is the map induced by that cochain map. -/
theorem homCohomologyMap_eq_homologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    homCohomologyMap f hf k =
      (HomologicalComplex.homologyMap (smoothCochainPullbackHom f hf) k).hom := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := smoothCocycleClass_surjective k x
  rw [homCohomologyMap_smoothCocycleClass]
  exact (homologyMap_eq_of_representatives (smoothCochainPullbackHom f hf) k
    (smoothCocycleClass_homologyι k c)
    (smoothCocycleClass_homologyι k (smoothCocyclesPullback f hf k c))).symm

/-- The induced isomorphism on de Rham classes intertwines pullbacks. -/
theorem deRhamCohomologyEquivSmoothForm_pullback
    [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ N] [BoundarylessManifold J N]
    (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) (x : deRhamCohomology (IM := J) (M := N) k) :
    deRhamCohomologyEquivSmoothForm I M k (pullbackCohomologyMap f hf k x) =
      TauCeti.deRhamCohomology.map f hf k (deRhamCohomologyEquivSmoothForm J N k x) := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ k)
    (deRhamComplexIso_pullback f hf)
  simp only [HomologicalComplex.homologyMap_comp, TauCeti.deRhamComplex.homologyMap_map] at h
  exact ConcreteCategory.congr_hom h x

end Pullback

section Cohomology

variable {E F : Type u} {H G : Type v} {M N : Type (max u w)}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [BoundarylessManifold J N]

/-- Integration is natural as an equality of morphisms of the original cochain complexes. -/
theorem deRhamCochainHom_naturality (f : M → N) (hf : ContMDiff I J ∞ f) :
    pullbackCochainMap f hf ≫ deRhamCochainHom I M =
      deRhamCochainHom J N ≫ smoothCochainPullbackHom f hf := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact deRhamCochainMap_pullback hf k α

/-- The original de Rham homomorphism intertwines pullback on both original cohomologies. -/
theorem deRhamHom_naturality (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (x : deRhamCohomology (IM := J) (M := N) k) :
    deRhamHom k (pullbackCohomologyMap f hf k x) =
      homCohomologyMap f hf k (deRhamHom k x) := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ k)
    (deRhamCochainHom_naturality f hf)
  simp only [HomologicalComplex.homologyMap_comp] at h
  rw [deRhamHom_eq_homologyMap, deRhamHom_eq_homologyMap, homCohomologyMap_eq_homologyMap]
  exact ConcreteCategory.congr_hom h x

end Cohomology
end IndexTheory.DeRham
