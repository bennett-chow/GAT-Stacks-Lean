import IndexTheory.DeRham.SimplexIntegral
import IndexTheory.DeRham.DeRhamMayerVietoris

/-! # Naturality of integration over smooth simplices and of the de Rham homomorphism

For a smooth map `f : M → N`, integrating the pulled-back form `f^* α` over a smooth simplex `σ`
of `M` is the same as integrating `α` over the pushed-forward simplex `f ∘ σ`
(`integralSimplex_pullback`); the special case of an open submanifold is
`integralSimplex_restrictOpens`. Consequently the de Rham cochain map commutes with pullbacks,
and the de Rham homomorphism `deRhamHom` is natural: it intertwines the de Rham pullback
`pullbackCohomologyMap f hf k` with the pullback `smoothCohomologyPullback f hf k` on smooth
singular cohomology (`deRhamHom_naturality`).
-/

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

omit [IsManifold I ∞ M] in
theorem SmoothSimplex.restrict_pushforward_val (σ : SmoothSimplex I M k)
    (U : TopologicalSpace.Opens M) (hU : ∀ x, σ.1 x ∈ U) :
    (σ.restrict U hU).pushforward Subtype.val contMDiff_subtype_val = σ :=
  SmoothSimplex.ext fun _ => rfl

/-- Integration is compatible with restriction to an open submanifold. -/
theorem integralSimplex_restrictOpens (U : TopologicalSpace.Opens M) (α : DifferentialForm I M k)
    (σ : SmoothSimplex I M k) (hU : ∀ x, σ.1 x ∈ U) :
    integralSimplex (restrictOpens I U k α) (σ.restrict U hU) = integralSimplex α σ := by
  have h := integralSimplex_pullback α contMDiff_subtype_val (σ.restrict U hU)
  rw [SmoothSimplex.restrict_pushforward_val] at h
  exact h

end Integration

section Cohomology

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type v} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type w} [TopologicalSpace N] [ChartedSpace G N]

/-! ### Pullback of smooth singular cochains -/

/-- Pullback of smooth singular cochains along a smooth map, `c ↦ (σ ↦ c (f ∘ σ))`. -/
def smoothCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    SmoothCochain J N k →ₗ[ℝ] SmoothCochain I M k where
  toFun c σ := c (σ.pushforward f hf)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smoothCochainPullback_apply (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : SmoothCochain J N k) (σ : SmoothSimplex I M k) :
    smoothCochainPullback f hf k c σ = c (σ.pushforward f hf) :=
  rfl

theorem smoothCoboundary_smoothCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : SmoothCochain J N k) :
    smoothCoboundary k (smoothCochainPullback f hf k c) =
      smoothCochainPullback f hf (k + 1) (smoothCoboundary k c) :=
  rfl

/-- The pullback of smooth singular cochains, as a map of cochain complexes. -/
def smoothCochainPullbackHom (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothCochainComplex J N ⟶ smoothCochainComplex I M where
  f k := ModuleCat.ofHom (smoothCochainPullback f hf k)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    simp only [smoothCochainComplex_d]
    exact smoothCoboundary_smoothCochainPullback f hf i c

/-- The pullback on smooth singular cohomology along a smooth map. -/
def smoothCohomologyPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    smoothSingularCohomology J N k →ₗ[ℝ] smoothSingularCohomology I M k :=
  (HomologicalComplex.homologyMap (smoothCochainPullbackHom f hf) k).hom

/-- Pullback of smooth singular cocycles. -/
def smoothCocyclePullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    (smoothCoboundary (I := J) (M := N) k).ker →ₗ[ℝ] (smoothCoboundary (I := I) (M := M) k).ker :=
  (smoothCochainPullback f hf k).restrict fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [smoothCoboundary_smoothCochainPullback, hc, map_zero]

theorem smoothCocyclePullback_apply (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : (smoothCoboundary (I := J) (M := N) k).ker) :
    (smoothCocyclePullback f hf k c : SmoothCochain I M k) = smoothCochainPullback f hf k c :=
  rfl

/-! ### Classes of cycles under maps of complexes -/

/-- A map of cochain complexes of real vector spaces sends the class `x` of a cycle `z` to the
class of `φ z`, recognised through `homologyι`. -/
private theorem homologyMap_apply_eq {K L : CochainComplex (ModuleCat.{w} ℝ) ℕ} (φ : K ⟶ L)
    (k : ℕ) {x : K.homology k} {y : L.homology k} {z : K.X k}
    (hx : K.homologyι k x = K.pOpcycles k z) (hy : L.homologyι k y = L.pOpcycles k (φ.f k z)) :
    HomologicalComplex.homologyMap φ k x = y := by
  apply (ModuleCat.mono_iff_injective (L.homologyι k)).mp inferInstance
  rw [hy]
  have h1 := congrArg (fun g => g x) (HomologicalComplex.homologyι_naturality (φ := φ) (i := k))
  have h2 := congrArg (fun g => g z) (HomologicalComplex.p_opcyclesMap (φ := φ) (i := k))
  exact h1.trans ((congrArg (HomologicalComplex.opcyclesMap φ k) hx).trans h2)

private theorem smoothCocycleClass_homologyι' (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k (α : SmoothCochain I M k) := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

theorem smoothCohomologyPullback_smoothCocycleClass (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : (smoothCoboundary (I := J) (M := N) k).ker) :
    smoothCohomologyPullback f hf k (smoothCocycleClass k c) =
      smoothCocycleClass k (smoothCocyclePullback f hf k c) :=
  homologyMap_apply_eq (smoothCochainPullbackHom f hf) k (smoothCocycleClass_homologyι' k c)
    (smoothCocycleClass_homologyι' k _)

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

private theorem closedFormToDeRham_homologyι' [BoundarylessManifold I M] (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    (deRhamCochainComplex (IM := I) (M := M)).homologyι k
        (closedFormToDeRham k α) =
      (deRhamCochainComplex (IM := I) (M := M)).pOpcycles k (α : DifferentialForm I M k) := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  let incl : ModuleCat.of ℝ (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker ⟶
      C.X k := ModuleCat.ofHom (exteriorDerivativeLinearMap k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : DifferentialForm I M k) = 0
    rw [deRhamCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

variable [BoundarylessManifold I M] [BoundarylessManifold J N]

/-- Pullback of closed forms. -/
def closedFormPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    (exteriorDerivativeLinearMap (IM := J) (M := N) k).ker →ₗ[ℝ]
      (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker :=
  (pullbackLinearMap f hf k).restrict fun α hα => by
    rw [LinearMap.mem_ker] at hα ⊢
    change exteriorDerivative (pullback f hf α) = 0
    rw [← exteriorDerivative_pullback f hf α]
    change pullbackLinearMap f hf (k + 1) (exteriorDerivativeLinearMap k α) = 0
    rw [hα, map_zero]

theorem closedFormPullback_apply (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := J) (M := N) k).ker) :
    (closedFormPullback f hf k α : DifferentialForm I M k) = pullback f hf α :=
  rfl

theorem pullbackCohomologyMap_closedFormToDeRham (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := J) (M := N) k).ker) :
    pullbackCohomologyMap f hf k (closedFormToDeRham k α) =
      closedFormToDeRham k (closedFormPullback f hf k α) :=
  homologyMap_apply_eq (pullbackCochainMap f hf) k (closedFormToDeRham_homologyι' k α)
    (closedFormToDeRham_homologyι' k _)

/-- Naturality of the de Rham homomorphism: `deRhamHom ∘ f^* = f^* ∘ deRhamHom`. -/
theorem deRhamHom_naturality (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : deRhamCohomology (IM := J) (M := N) k) :
    deRhamHom k (pullbackCohomologyMap f hf k c) =
      smoothCohomologyPullback f hf k (deRhamHom k c) := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective k c
  rw [pullbackCohomologyMap_closedFormToDeRham]
  change deRhamToSmoothCohomology deRhamCochainMap deRhamCochainMap_exteriorDerivative k
      (closedFormToDeRham k (closedFormPullback f hf k α)) =
    smoothCohomologyPullback f hf k (deRhamToSmoothCohomology deRhamCochainMap
      deRhamCochainMap_exteriorDerivative k (closedFormToDeRham k α))
  rw [deRhamToSmoothCohomology_closedFormToDeRham, deRhamToSmoothCohomology_closedFormToDeRham,
    smoothCohomologyPullback_smoothCocycleClass]
  congr 1
  apply Subtype.ext
  rw [smoothCocyclePullback_apply, deRhamCocycleMap_apply, deRhamCocycleMap_apply,
    closedFormPullback_apply, deRhamCochainMap_pullback]
  rfl

/-- Naturality of the de Rham homomorphism, as an equality of linear maps. -/
theorem deRhamHom_comp_pullbackCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    deRhamHom k ∘ₗ (pullbackCohomologyMap f hf k).hom =
      smoothCohomologyPullback f hf k ∘ₗ deRhamHom k :=
  LinearMap.ext (deRhamHom_naturality f hf k)

end Cohomology

end IndexTheory.DeRham
