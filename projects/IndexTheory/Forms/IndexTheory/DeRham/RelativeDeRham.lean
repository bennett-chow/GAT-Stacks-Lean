import IndexTheory.DeRham.RelativeCone
import IndexTheory.DeRham.DeRhamSingularSigmaCompact
import IndexTheory.DeRham.SSetRelativeCohomology
import IndexTheory.DeRham.SSetCochainComplexMap
import DifferentialGeometry.Topology.Homology.SingularPair
import IndexTheory.Topology.LefschetzBoundarySignature
import IndexTheory.Topology.ImageCupPairingSignatureInvariance

/-!
# Relative de Rham theorem

For an open subset `A` of a σ-compact boundaryless manifold `M`, the cohomology of the mapping
cone of the restriction `Ω(M) → Ω(A)` is the real singular relative cohomology `H(M, A; ℝ)`
(`relDeRhamEquiv`). For a compact manifold with boundary `K`, with `U = int K` and `A` an open
collar part of `U`, this computes `H(K, ∂K; ℝ)` (`exists_relDeRham_boundary`).
-/

noncomputable section

open CategoryTheory TopologicalSpace
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

section ConcreteRelative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

variable (M) in
/-- Restriction of continuous singular cochains to smooth simplices, as a cochain map. -/
def singularToSmoothCochainHom :
    ssetCochainComplex (TopCat.toSSet.obj (TopCat.of M)) ⟶ smoothCochainComplex I M where
  f k := ModuleCat.ofHom (singularToSmoothCochain I M k)
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [ssetCochainComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact smoothCoboundary_singularToSmoothCochain i f

theorem homologyMap_singularToSmoothCochainHom (k : ℕ)
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k) :
    (HomologicalComplex.homologyMap (singularToSmoothCochainHom I M) k).hom x =
      singularToSmoothCohomology I M k x := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  rw [singularToSmoothCohomology_ssetCocycleClass]
  apply (ModuleCat.mono_iff_injective ((smoothCochainComplex I M).homologyι k)).mp inferInstance
  rw [smoothCocycleClass_homologyι', singularToSmoothCocycle_coe]
  have h := congrArg (fun f => f (ssetCocycleClass k α))
    (HomologicalComplex.homologyι_naturality (singularToSmoothCochainHom I M) k)
  change _ = (HomologicalComplex.opcyclesMap (singularToSmoothCochainHom I M) k)
    ((ssetCochainComplex _).homologyι k (ssetCocycleClass k α)) at h
  rw [ssetCocycleClass_homologyι] at h
  exact h.trans (congrArg (fun f => f α.val)
    (HomologicalComplex.p_opcyclesMap (singularToSmoothCochainHom I M) k))

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem singularToSmoothCochainHom_bijective (k : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (singularToSmoothCochainHom I M) k).hom := by
  have h : (HomologicalComplex.homologyMap (singularToSmoothCochainHom I M) k).hom =
      singularToSmoothCohomology I M k := LinearMap.ext (homologyMap_singularToSmoothCochainHom I k)
  rw [h]
  exact singularToSmoothCohomology_bijective_of_sigmaCompact I k

theorem deRhamCochainHom_bijective (k : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (deRhamCochainHom I M) k).hom := by
  rw [← deRhamHom_eq_homologyMap]
  exact isDeRhamIso_of_sigmaCompactSpace I k

variable (A : Opens M)

variable (M) in
/-- Restriction of differential forms to the open set `A`, as a cochain map. -/
def formRestrictHom : deRhamCochainComplex (IM := I) (M := M) ⟶ deRhamCochainComplex (IM := I) (M := A) :=
  pullbackCochainMap (Subtype.val : A → M) contMDiff_subtype_val

variable (M) in
/-- Restriction of smooth singular cochains to the open set `A`. -/
def smoothRestrictHom : smoothCochainComplex I M ⟶ smoothCochainComplex I A :=
  smoothCochainPullbackHom (Subtype.val : A → M) contMDiff_subtype_val

variable (M) in
/-- Restriction of continuous singular cochains to the open set `A`. -/
def singularRestrictHom : ssetCochainComplex (TopCat.toSSet.obj (TopCat.of M)) ⟶
    ssetCochainComplex (TopCat.toSSet.obj (TopCat.of A)) :=
  ssetCochainMap (pair (TopCat.of M) (A : Set M)).hom

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem deRham_restrict_square :
    deRhamCochainHom I M ≫ smoothRestrictHom I M A =
      formRestrictHom I M A ≫ deRhamCochainHom I A := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  funext τ
  exact (integralSimplex_pullback η contMDiff_subtype_val τ).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem singular_restrict_square :
    singularToSmoothCochainHom I M ≫ smoothRestrictHom I M A =
      singularRestrictHom M A ≫ singularToSmoothCochainHom I A := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  funext τ
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- Simplices of `A` are simplices of `M`: the induced map of singular sets is injective. -/
theorem pairHom_app_injective (k : ℕ) :
    Function.Injective ((pair (TopCat.of M) (A : Set M)).hom.app (Opposite.op ⦋k⦌)) := by
  have hm : Mono (pair (TopCat.of M) (A : Set M)).hom :=
    inferInstanceAs (Mono (TopCat.toSSet.map (incl (TopCat.of M) (A : Set M))))
  have := (NatTrans.mono_iff_mono_app _).mp hm (Opposite.op ⦋k⦌)
  exact (mono_iff_injective _).mp this

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem singularRestrictHom_surjective (k : ℕ) :
    Function.Surjective ((singularRestrictHom M A).f k).hom := by
  intro g
  classical
  refine ⟨Function.extend ((pair (TopCat.of M) (A : Set M)).hom.app (Opposite.op ⦋k⦌)) g 0, ?_⟩
  funext σ
  exact (pairHom_app_injective A k).extend_apply g 0 σ

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem relativeInclusion_comp_singularRestrictHom :
    ssetRelativeCochainInclusion (pair (TopCat.of M) (A : Set M)) ≫ singularRestrictHom M A = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact f.2

/-- Forms: the relative de Rham complex of `(M, A)` and the smooth relative complex. -/
theorem relCone_deRham_bijective (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (relConeMap (deRhamCochainHom I M) (deRhamCochainHom I A) (deRham_restrict_square I A)) n).hom :=
  have : SigmaCompactSpace A := sigmaCompactSpace_opens I A
  relConeMap_bijective _ _ _ (deRhamCochainHom_bijective I) (deRhamCochainHom_bijective I) n

theorem relCone_singular_bijective (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (relConeMap (singularToSmoothCochainHom I M) (singularToSmoothCochainHom I A)
        (singular_restrict_square I A)) n).hom :=
  have : SigmaCompactSpace A := sigmaCompactSpace_opens I A
  relConeMap_bijective _ _ _ (singularToSmoothCochainHom_bijective I)
    (singularToSmoothCochainHom_bijective I) n

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem relCone_kernel_bijective (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (kerToRelCone (ssetRelativeCochainInclusion (pair (TopCat.of M) (A : Set M)))
        (singularRestrictHom M A) (relativeInclusion_comp_singularRestrictHom A)) n).hom :=
  kerToRelCone_bijective _ (fun _ => Subtype.val_injective) (singularRestrictHom_surjective A)
    (fun k f hf => ⟨(⟨f, hf⟩ : ssetRelativeCochains (pair (TopCat.of M) (A : Set M)) k), rfl⟩) n

/-- **The relative de Rham theorem for open pairs.** For an open subset `A` of a σ-compact
Hausdorff boundaryless manifold `M`, the cohomology of the relative de Rham complex (the mapping
cone of the restriction `Ω(M) → Ω(A)`) is the real singular relative cohomology `H^n(M, A; ℝ)`. -/
def relDeRhamEquiv (n : ℕ) :
    (relCone (formRestrictHom I M A)).homology n ≃ₗ[ℝ]
      ssetRelativeCohomology (pair (TopCat.of M) (A : Set M)) n :=
  (LinearEquiv.ofBijective _ (relCone_deRham_bijective I A n)).trans
    ((LinearEquiv.ofBijective _ (relCone_singular_bijective I A n)).symm.trans
      (LinearEquiv.ofBijective _ (relCone_kernel_bijective A n)).symm)

end ConcreteRelative

end IndexTheory.DeRham

end

noncomputable section

open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-- The pullback along an isomorphism of simplicial pairs is bijective on relative cohomology. -/
theorem bijective_ssetRelativeCohomologyPullback_of_iso {P Q : SSetPair.{0}} (e : P ≅ Q)
    (k : ℕ) : Function.Bijective (ssetRelativeCohomologyPullback e.hom k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨ssetRelativeCohomologyPullback e.inv k, ?_, ?_⟩
  · intro y
    rw [← ssetRelativeCohomologyPullback_comp, e.inv_hom_id, ssetRelativeCohomologyPullback_id]
  · intro x
    rw [← ssetRelativeCohomologyPullback_comp, e.hom_inv_id, ssetRelativeCohomologyPullback_id]

section BoundaryRelative

variable {n : ℕ} {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace (n + 1)) K]
  [IsManifold (𝓡∂ (n + 1)) ∞ K] [T2Space K] [CompactSpace K]

attribute [local instance] Topology.interiorOpensChartedSpace

local instance interiorOpens_isManifold :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (Topology.interiorOpens (n := n) (M := K)) :=
  DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞

local instance interiorOpens_sigmaCompact :
    SigmaCompactSpace (Topology.interiorOpens (n := n) (M := K)) :=
  sigmaCompactSpace_opens (𝓡∂ (n + 1)) _

/-- **The relative de Rham theorem for a compact manifold with boundary.** Let `K` be a compact
manifold with boundary and `U = int K` its interior (a manifold without boundary). There is a
continuous `r ≥ 0` vanishing exactly on `∂K` and `b > 0` such that, with `A = {r < b} ∩ U` the
open collar part of the interior, the relative de Rham complex of `(U, A)` (the mapping cone of
the restriction `Ω(U) → Ω(A)`) computes the real singular relative cohomology `H^m(K, ∂K; ℝ)`
in every degree. -/
theorem exists_relDeRham_boundary :
    ∃ r : C(K, ℝ), (∀ x, 0 ≤ r x) ∧ (∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary K) ∧
      ∃ b : ℝ, ∃ _ : 0 < b, ∀ m : ℕ,
        Nonempty ((relCone (formRestrictHom 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
            (Topology.interiorOpens (n := n) (M := K))
            ⟨{x | r x < b}, isOpen_lt (r.continuous.comp continuous_subtype_val)
              continuous_const⟩)).homology m ≃ₗ[ℝ]
          ssetRelativeCohomology (pair (TopCat.of K) ((𝓡∂ (n + 1)).boundary K)) m) := by
  obtain ⟨r, hrn, hrzero, a, ha, h⟩ :=
    exists_definingFunction_boundary_relativeCohomology (n := n) (M := K)
  refine ⟨r, hrn, hrzero, a, ha, fun m => ⟨?_⟩⟩
  have hb : MapsTo (𝟙 (TopCat.of K)) ((𝓡∂ (n + 1)).boundary K) {x | r x < a} := by
    intro x hx
    change r x < a
    rw [(hrzero x).mpr hx]
    exact ha
  obtain ⟨h1, h2⟩ := h a ha le_rfl hb m
  have hS : ((Topology.interiorOpens (n := n) (M := K) : Opens K) : Set K) = {x | 0 < r x} := by
    ext x
    change x ∉ (𝓡∂ (n + 1)).boundary K ↔ 0 < r x
    rw [← hrzero]
    exact ⟨fun hx => lt_of_le_of_ne (hrn x) (Ne.symm hx), fun hx => hx.ne'⟩
  let φ := Homeomorph.setCongr hS
  have himg : φ '' {x : (Topology.interiorOpens (n := n) (M := K)) | r x < a} =
      {x : {x | 0 < r x} | (x : K) ∈ {x | r x < a}} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨φ.symm x, hx, φ.apply_symm_apply x⟩
  let e := IndexTheory.pairIsoOfHomeomorph (X := TopCat.of (Topology.interiorOpens (n := n) (M := K)))
    (Y := TopCat.of {x | 0 < r x}) φ himg
  let e1 := LinearEquiv.ofBijective _ h1
  let e2 := LinearEquiv.ofBijective _ h2
  let e3 := LinearEquiv.ofBijective _ (bijective_ssetRelativeCohomologyPullback_of_iso e m)
  exact (relDeRhamEquiv (M := Topology.interiorOpens (n := n) (M := K))
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) _ m).trans (e3.symm.trans (e2.symm.trans e1))

end BoundaryRelative

end IndexTheory.DeRham
