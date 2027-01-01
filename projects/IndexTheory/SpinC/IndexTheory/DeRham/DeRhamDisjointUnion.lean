import IndexTheory.DeRham.DeRhamMayerVietoris
import IndexTheory.Topology.DeRhamClass

/-! # De Rham cohomology of a disjoint union of open sets

For a family `U : ι → Opens M` of pairwise disjoint open sets (any index type), restriction of
forms is a linear isomorphism `Ω^n(⨆ i, U i) ≃ Π i, Ω^n(U i)` commuting with `d`
(`djRestrictEquiv`, `djRestrict_exteriorDerivative`; the inverse glues a family of forms,
`djGlue`, smooth because smoothness is local). In cohomology, restriction gives a linear
isomorphism `H^n(⨆ i, U i) ≃ Π i, H^n(U i)` (`djCohomologyEquiv`), natural under restriction to
smaller disjoint open sets (`djCohomologyEquiv_naturality`). If the `U i` cover `M`, we get
`H^n(M) ≃ Π i, H^n(U i)` (`djCohomologyEquivOfCover`).

The cohomology statements are proved on closed representatives (`closedFormToDeRham`), using
that pullback in cohomology is computed on representatives
(`djPullbackCohomologyMap_closedFormToDeRham`).
-/

noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

universe u v w

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

/-! ### Closed-form representatives and pullback -/

section ClosedForms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type w} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N]

theorem djClosedFormToDeRham_homologyι (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := N) k).ker) :
    ((deRhamCochainComplex (IM := I) (M := N)).homologyι k).hom (closedFormToDeRham k α) =
      ((deRhamCochainComplex (IM := I) (M := N)).pOpcycles k).hom
        (α : DifferentialForm I N k) := by
  let C := deRhamCochainComplex (IM := I) (M := N)
  let incl : ModuleCat.of ℝ (exteriorDerivativeLinearMap (IM := I) (M := N) k).ker ⟶
      C.X k := ModuleCat.ofHom (exteriorDerivativeLinearMap k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : DifferentialForm I N k) = 0
    rw [deRhamCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f.hom α) h

/-- In degree zero, a closed form with zero de Rham class is zero. -/
theorem closedFormToDeRham_zero_eq_zero'
    (α : (exteriorDerivativeLinearMap (IM := I) (M := N) 0).ker)
    (h : closedFormToDeRham 0 α = 0) : (α : DifferentialForm I N 0) = 0 := by
  let C := deRhamCochainComplex (IM := I) (M := N)
  have h' : closedFormToDeRham 0 α = closedFormToDeRham 0 0 := by
    rw [h, LinearMap.map_zero]
  have h1 : (C.pOpcycles 0).hom (α : DifferentialForm I N 0) =
      (C.pOpcycles 0).hom ((0 : (exteriorDerivativeLinearMap (IM := I) (M := N) 0).ker) :
        DifferentialForm I N 0) := by
    rw [← djClosedFormToDeRham_homologyι, ← djClosedFormToDeRham_homologyι, h']
  have h2 := (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).1 h1
  change (α : DifferentialForm I N 0) - _ ∈
    (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range at h2
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h2
  have h3 : (α : DifferentialForm I N 0) -
      ((0 : (exteriorDerivativeLinearMap (IM := I) (M := N) 0).ker) :
        DifferentialForm I N 0) = 0 := h2
  rw [ZeroMemClass.coe_zero, sub_zero] at h3
  exact h3

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type v} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N' : Type w} [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  [BoundarylessManifold I' N']

theorem pullback_mem_ker_exteriorDerivative (g : N → N') (hg : ContMDiff I I' ∞ g) {k : ℕ}
    (α : (exteriorDerivativeLinearMap (IM := I') (M := N') k).ker) :
    pullback g hg (α : DifferentialForm I' N' k) ∈
      (exteriorDerivativeLinearMap (IM := I) (M := N) k).ker := by
  rw [LinearMap.mem_ker]
  change exteriorDerivative (pullback g hg (α : DifferentialForm I' N' k)) = 0
  rw [← exteriorDerivative_pullback]
  have hα : exteriorDerivative (α : DifferentialForm I' N' k) = 0 := α.property
  rw [hα]
  exact map_zero (pullbackLinearMap g hg (k + 1))

/-- Pullback in de Rham cohomology is computed on closed representatives. -/
theorem djPullbackCohomologyMap_closedFormToDeRham (g : N → N') (hg : ContMDiff I I' ∞ g)
    (k : ℕ) (α : (exteriorDerivativeLinearMap (IM := I') (M := N') k).ker) :
    (pullbackCohomologyMap g hg k).hom (closedFormToDeRham k α) =
      closedFormToDeRham k ⟨pullback g hg (α : DifferentialForm I' N' k),
        pullback_mem_ker_exteriorDerivative g hg α⟩ := by
  apply (ModuleCat.mono_iff_injective
    ((deRhamCochainComplex (IM := I) (M := N)).homologyι k)).mp inferInstance
  have h1 := congrArg (fun f => f.hom (closedFormToDeRham k α))
    (HomologicalComplex.homologyι_naturality (pullbackCochainMap g hg) k)
  have h2 := congrArg (fun f => f.hom (α : DifferentialForm I' N' k))
    (HomologicalComplex.p_opcyclesMap (pullbackCochainMap g hg) k)
  exact h1.trans ((congrArg (HomologicalComplex.opcyclesMap (pullbackCochainMap g hg) k).hom
    (djClosedFormToDeRham_homologyι k α)).trans (h2.trans
      (djClosedFormToDeRham_homologyι k ⟨pullback g hg (α : DifferentialForm I' N' k),
        pullback_mem_ker_exteriorDerivative g hg α⟩).symm))

end ClosedForms

/-! ### Forms on a disjoint union of open sets -/

section Gluing

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (U : ι → Opens M)

theorem eq_of_mem_of_mem_of_pairwiseDisjoint {U : ι → Opens M} (hU : Pairwise (Disjoint on U))
    {x : M} {i j : ι} (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
  by_contra hij
  have hx : x ∈ U i ⊓ U j := Opens.mem_inf.mpr ⟨hi, hj⟩
  rw [(hU hij).eq_bot] at hx
  simp at hx

/-- Restriction of forms from `⨆ i, U i` to each `U i`. -/
def djRestrict (n : ℕ) :
    DifferentialForm I (⨆ i, U i : Opens M) n →ₗ[ℝ] ∀ i, DifferentialForm I (U i) n :=
  LinearMap.pi fun i => restrictIncl I (le_iSup U i) n

theorem djRestrict_apply (n : ℕ) (η : DifferentialForm I (⨆ i, U i : Opens M) n) (i : ι) :
    djRestrict I U n η i = restrictIncl I (le_iSup U i) n η := rfl

/-- The raw glued family of a family of forms on the `U i`. -/
def djGlueRaw {n : ℕ} (α : ∀ i, DifferentialForm I (U i) n) (x : M) : E [⋀^Fin n]→L[ℝ] ℝ :=
  open Classical in if h : ∃ i, x ∈ U i then extendByZero I (α h.choose) x else 0

variable {U}

theorem djGlueRaw_of_mem (hU : Pairwise (Disjoint on U)) {n : ℕ}
    (α : ∀ i, DifferentialForm I (U i) n) {x : M} {i : ι} (hx : x ∈ U i) :
    djGlueRaw I U α x = extendByZero I (α i) x := by
  have h : ∃ j, x ∈ U j := ⟨i, hx⟩
  have hc : h.choose = i := eq_of_mem_of_mem_of_pairwiseDisjoint hU h.choose_spec hx
  unfold djGlueRaw
  rw [dite_eq_left h, hc]

theorem contMDiffAt_formCoord_djGlueRaw (hU : Pairwise (Disjoint on U)) {n : ℕ}
    (α : ∀ i, DifferentialForm I (U i) n) {x : M} (hx : x ∈ (⨆ i, U i : Opens M)) :
    ContMDiffAt I 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ) ∞ (formCoord I x (djGlueRaw I U α)) x := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  refine (contMDiffAt_formCoord_extendByZero I (α i) hi).congr_of_eventuallyEq ?_
  filter_upwards [(U i).isOpen.mem_nhds hi] with z hz
  exact formCoord_apply_congr I (djGlueRaw_of_mem I hU α hz)

/-- Gluing a family of forms on pairwise disjoint open sets. -/
def djGlue (hU : Pairwise (Disjoint on U)) {n : ℕ} (α : ∀ i, DifferentialForm I (U i) n) :
    DifferentialForm I (⨆ i, U i : Opens M) n :=
  formOnOpensOfCoord I (⨆ i, U i) (djGlueRaw I U α)
    (fun _ hx => contMDiffAt_formCoord_djGlueRaw I hU α hx)

theorem restrictIncl_djGlue (hU : Pairwise (Disjoint on U)) {n : ℕ}
    (α : ∀ i, DifferentialForm I (U i) n) (i : ι) :
    restrictIncl I (le_iSup U i) n (djGlue I hU α) = α i := by
  apply ContMDiffSection.ext
  intro q
  exact (restrictIncl_apply I _ _ q).trans
    ((extendByZero_of_mem I _ (le_iSup U i q.2)).trans
      ((djGlueRaw_of_mem I hU α q.2).trans (extendByZero_val I (α i) q)))

theorem djRestrict_djGlue (hU : Pairwise (Disjoint on U)) {n : ℕ}
    (α : ∀ i, DifferentialForm I (U i) n) : djRestrict I U n (djGlue I hU α) = α :=
  funext fun i => restrictIncl_djGlue I hU α i

theorem djRestrict_injective (n : ℕ) : Function.Injective (djRestrict I U n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro η hη
  apply ContMDiffSection.ext
  intro p
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp p.2
  have h := congrArg (fun φ => φ i ⟨p, hi⟩) hη
  exact (extendByZero_val I η p).symm.trans
    ((restrictIncl_apply I (le_iSup U i) η ⟨p, hi⟩).symm.trans h)

theorem djRestrict_surjective (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    Function.Surjective (djRestrict I U n) :=
  fun α => ⟨djGlue I hU α, djRestrict_djGlue I hU α⟩

/-- Restriction is a linear isomorphism `Ω^n(⨆ i, U i) ≃ Π i, Ω^n(U i)` for pairwise disjoint
open sets. -/
def djRestrictEquiv (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    DifferentialForm I (⨆ i, U i : Opens M) n ≃ₗ[ℝ] ∀ i, DifferentialForm I (U i) n :=
  LinearEquiv.ofBijective (djRestrict I U n)
    ⟨djRestrict_injective I n, djRestrict_surjective I hU n⟩

theorem djRestrictEquiv_apply (hU : Pairwise (Disjoint on U)) (n : ℕ)
    (η : DifferentialForm I (⨆ i, U i : Opens M) n) :
    djRestrictEquiv I hU n η = djRestrict I U n η := rfl

variable [BoundarylessManifold I M]

/-- The restriction isomorphism commutes with the exterior derivative. -/
theorem djRestrict_exteriorDerivative (n : ℕ) (η : DifferentialForm I (⨆ i, U i : Opens M) n) :
    djRestrict I U (n + 1) (exteriorDerivative η) =
      fun i => exteriorDerivative (djRestrict I U n η i) :=
  funext fun i => (exteriorDerivative_restrictIncl I (le_iSup U i) η).symm

end Gluing

/-! ### De Rham cohomology of a disjoint union -/

section Cohomology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {ι : Type*} (U : ι → Opens M)

/-- Restriction in de Rham cohomology `H^n(⨆ i, U i) → Π i, H^n(U i)`. -/
def djRestrictCoh (n : ℕ) :
    deRhamCohomology (IM := I) (M := (⨆ i, U i : Opens M)) n →ₗ[ℝ]
      ∀ i, deRhamCohomology (IM := I) (M := U i) n :=
  LinearMap.pi fun i =>
    (pullbackCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) n).hom

theorem djRestrictCoh_apply (n : ℕ)
    (c : deRhamCohomology (IM := I) (M := (⨆ i, U i : Opens M)) n) (i : ι) :
    djRestrictCoh I U n c i =
      (pullbackCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) n).hom c :=
  rfl

variable {U}

theorem djRestrictCoh_closedFormToDeRham (n : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := (⨆ i, U i : Opens M)) n).ker) (i : ι) :
    djRestrictCoh I U n (closedFormToDeRham n α) i =
      closedFormToDeRham n ⟨restrictIncl I (le_iSup U i) n α,
        pullback_mem_ker_exteriorDerivative _ (contMDiff_inclusion _) α⟩ :=
  djPullbackCohomologyMap_closedFormToDeRham _ (contMDiff_inclusion _) n α

theorem djRestrictCoh_surjective (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    Function.Surjective (djRestrictCoh I U n) := by
  intro c
  choose α hα using fun i => closedFormToDeRham_surjective (I := I) (M := U i) n (c i)
  let η := djGlue I hU (fun i => (α i : DifferentialForm I (U i) n))
  have hη : η ∈ (exteriorDerivativeLinearMap (IM := I) (M := (⨆ i, U i : Opens M)) n).ker := by
    rw [LinearMap.mem_ker]
    apply djRestrict_injective I (n + 1)
    rw [map_zero]
    change djRestrict I U (n + 1) (exteriorDerivative η) = 0
    rw [djRestrict_exteriorDerivative, djRestrict_djGlue]
    funext i
    exact (α i).property
  refine ⟨closedFormToDeRham n ⟨η, hη⟩, funext fun i => ?_⟩
  rw [djRestrictCoh_closedFormToDeRham, ← hα i]
  congr 1
  exact Subtype.ext (restrictIncl_djGlue I hU _ i)

theorem djRestrictCoh_injective (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    Function.Injective (djRestrictCoh I U n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  obtain ⟨ζ, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := (⨆ i, U i : Opens M)) n c
  have hres : ∀ i, closedFormToDeRham n ⟨restrictIncl I (le_iSup U i) n ζ,
      pullback_mem_ker_exteriorDerivative _ (contMDiff_inclusion _) ζ⟩ = 0 := fun i =>
    (djRestrictCoh_closedFormToDeRham I n ζ i).symm.trans (congrFun hc i)
  cases n with
  | zero =>
    have h0 : (ζ : DifferentialForm I (⨆ i, U i : Opens M) 0) = 0 := by
      apply djRestrict_injective I 0
      rw [map_zero]
      funext i
      exact closedFormToDeRham_zero_eq_zero' _ (hres i)
    have hζ : ζ = 0 := Subtype.ext h0
    rw [hζ, map_zero]
  | succ k =>
    have hex : ∀ i, ∃ γ : DifferentialForm I (U i) k,
        exteriorDerivative γ = restrictIncl I (le_iSup U i) (k + 1) ζ := by
      intro i
      obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff k _ 0).1 ((hres i).trans (map_zero _).symm)
      exact ⟨γ, hγ.trans (by simp)⟩
    choose γ hγ using hex
    have hd : exteriorDerivative (djGlue I hU γ) = (ζ : DifferentialForm I _ (k + 1)) := by
      apply djRestrict_injective I (k + 1)
      rw [djRestrict_exteriorDerivative, djRestrict_djGlue]
      funext i
      exact hγ i
    rw [← map_zero (closedFormToDeRham (I := I) (M := (⨆ i, U i : Opens M)) (k + 1))]
    exact (closedFormToDeRham_eq_iff k ζ 0).2 ⟨djGlue I hU γ, hd.trans (by simp)⟩

/-- **De Rham cohomology of a disjoint union of open sets.** For pairwise disjoint open sets
`U i`, restriction gives a linear isomorphism `H^n(⨆ i, U i) ≃ Π i, H^n(U i)`. -/
def djCohomologyEquiv (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    deRhamCohomology (IM := I) (M := (⨆ i, U i : Opens M)) n ≃ₗ[ℝ]
      ∀ i, deRhamCohomology (IM := I) (M := U i) n :=
  LinearEquiv.ofBijective (djRestrictCoh I U n)
    ⟨djRestrictCoh_injective I hU n, djRestrictCoh_surjective I hU n⟩

theorem djCohomologyEquiv_apply (hU : Pairwise (Disjoint on U)) (n : ℕ)
    (c : deRhamCohomology (IM := I) (M := (⨆ i, U i : Opens M)) n) (i : ι) :
    djCohomologyEquiv I hU n c i =
      (pullbackCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) n).hom c :=
  rfl

/-- Naturality of the restriction map under restriction to smaller open sets `V i ≤ U i`. -/
theorem djRestrictCoh_naturality {V : ι → Opens M} (hVU : ∀ i, V i ≤ U i) (n : ℕ)
    (c : deRhamCohomology (IM := I) (M := (⨆ i, U i : Opens M)) n) (i : ι) :
    djRestrictCoh I V n ((pullbackCohomologyMap (Opens.inclusion (iSup_mono hVU))
        (contMDiff_inclusion _) n).hom c) i =
      (pullbackCohomologyMap (Opens.inclusion (hVU i)) (contMDiff_inclusion _) n).hom
        (djRestrictCoh I U n c i) :=
  (congrArg (fun φ => φ.hom c) (pullbackCohomologyMap_comp (Opens.inclusion (le_iSup V i))
    (contMDiff_inclusion _) (Opens.inclusion (iSup_mono hVU)) (contMDiff_inclusion _) n)).symm.trans
    (congrArg (fun φ => φ.hom c) (pullbackCohomologyMap_comp (Opens.inclusion (hVU i))
      (contMDiff_inclusion _) (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) n))

/-- Naturality of `djCohomologyEquiv` under restriction to smaller pairwise disjoint open sets
`V i ≤ U i`. -/
theorem djCohomologyEquiv_naturality (hU : Pairwise (Disjoint on U)) {V : ι → Opens M}
    (hV : Pairwise (Disjoint on V)) (hVU : ∀ i, V i ≤ U i) (n : ℕ)
    (c : deRhamCohomology (IM := I) (M := (⨆ i, U i : Opens M)) n) (i : ι) :
    djCohomologyEquiv I hV n ((pullbackCohomologyMap (Opens.inclusion (iSup_mono hVU))
        (contMDiff_inclusion _) n).hom c) i =
      (pullbackCohomologyMap (Opens.inclusion (hVU i)) (contMDiff_inclusion _) n).hom
        (djCohomologyEquiv I hU n c i) :=
  djRestrictCoh_naturality I hVU n c i

end Cohomology

/-! ### A manifold that is a disjoint union of open sets -/

section Cover

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem pullbackCohomologyMap_eq_id' {N : Type w} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [BoundarylessManifold I N] {φ : N → N} (hφ : ContMDiff I I ∞ φ)
    (h : ∀ x, φ x = x) (n : ℕ) : pullbackCohomologyMap φ hφ n = 𝟙 _ := by
  obtain rfl : φ = id := funext h
  exact pullbackCohomologyMap_id n

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Mutually inverse smooth maps induce inverse linear isomorphisms in de Rham cohomology. -/
def cohomologyEquivOfInverse {N N' : Type w} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [BoundarylessManifold I N] [TopologicalSpace N'] [ChartedSpace H N']
    [IsManifold I ∞ N'] [BoundarylessManifold I N'] (f : N → N') (hf : ContMDiff I I ∞ f)
    (g : N' → N) (hg : ContMDiff I I ∞ g) (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x)
    (n : ℕ) :
    deRhamCohomology (IM := I) (M := N') n ≃ₗ[ℝ] deRhamCohomology (IM := I) (M := N) n where
  toFun := (pullbackCohomologyMap f hf n).hom
  invFun := (pullbackCohomologyMap g hg n).hom
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv a := by
    have h := (pullbackCohomologyMap_comp g hg f hf n).symm.trans
      (pullbackCohomologyMap_eq_id' I (hf.comp hg) hfg n)
    exact congrArg (fun φ => φ.hom a) h
  right_inv b := by
    have h := (pullbackCohomologyMap_comp f hf g hg n).symm.trans
      (pullbackCohomologyMap_eq_id' I (hg.comp hf) hgf n)
    exact congrArg (fun φ => φ.hom b) h

/-- `H(M) ≃ H(⊤)` for the open submanifold `⊤ : Opens M`. -/
def topCohomologyEquiv (n : ℕ) :
    deRhamCohomology (IM := I) (M := M) n ≃ₗ[ℝ]
      deRhamCohomology (IM := I) (M := (⊤ : Opens M)) n :=
  cohomologyEquivOfInverse I (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val
    (fun x => (⟨x, Opens.mem_top x⟩ : (⊤ : Opens M)))
    ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id) (fun _ => rfl) (fun _ => rfl) n

/-- `H(W) ≃ H(W')` for equal open sets `W = W'`. -/
def opensEqCohomologyEquiv {W W' : Opens M} (h : W = W') (n : ℕ) :
    deRhamCohomology (IM := I) (M := W') n ≃ₗ[ℝ] deRhamCohomology (IM := I) (M := W) n :=
  cohomologyEquivOfInverse I (Opens.inclusion h.le) (contMDiff_inclusion _)
    (Opens.inclusion h.ge) (contMDiff_inclusion _) (fun _ => rfl) (fun _ => rfl) n

variable {ι : Type*} {U : ι → Opens M}

/-- **De Rham cohomology of a manifold that is a disjoint union of open sets.** If the pairwise
disjoint open sets `U i` cover `M`, restriction gives `H^n(M) ≃ Π i, H^n(U i)`. -/
def djCohomologyEquivOfCover (hU : Pairwise (Disjoint on U)) (hcov : ⨆ i, U i = ⊤) (n : ℕ) :
    deRhamCohomology (IM := I) (M := M) n ≃ₗ[ℝ] ∀ i, deRhamCohomology (IM := I) (M := U i) n :=
  (topCohomologyEquiv I n).trans
    ((opensEqCohomologyEquiv I hcov n).trans (djCohomologyEquiv I hU n))

theorem djCohomologyEquivOfCover_apply (hU : Pairwise (Disjoint on U))
    (hcov : ⨆ i, U i = ⊤) (n : ℕ) (c : deRhamCohomology (IM := I) (M := M) n) (i : ι) :
    djCohomologyEquivOfCover I hU hcov n c i =
      (pullbackCohomologyMap (Subtype.val : U i → M) contMDiff_subtype_val n).hom c := by
  have h1 := congrArg (fun φ => φ.hom c) (pullbackCohomologyMap_comp
    (Opens.inclusion hcov.le) (contMDiff_inclusion _)
    (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val n)
  have h2 := congrArg (fun φ => φ.hom c) (pullbackCohomologyMap_comp
    (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _)
    (Subtype.val ∘ Opens.inclusion hcov.le) (contMDiff_subtype_val.comp (contMDiff_inclusion _))
    n)
  exact (congrArg (pullbackCohomologyMap (Opens.inclusion (le_iSup U i))
    (contMDiff_inclusion _) n).hom h1.symm).trans h2.symm

end Cover

end IndexTheory.DeRham
