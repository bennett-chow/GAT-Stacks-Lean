import IndexTheory.DeRham.SmoothSingularHomotopy
import IndexTheory.DeRham.DeRhamHomNatural
import IndexTheory.DeRham.DeRhamDisjointUnion

/-! # Smooth singular cohomology of a disjoint union; diffeomorphism invariance

* Functoriality of `smoothCohomologyMap` (`smoothCohomologyMap_comp`, `smoothCohomologyMap_id`)
  and diffeomorphism invariance: mutually inverse smooth maps, in particular a diffeomorphism
  `Φ : M ≃ₘ⟮I, I'⟯ N`, induce linear isomorphisms of smooth singular cohomology
  (`smoothCohomologyEquivOfInverse`, `smoothCohomologyEquivOfDiffeomorph`), compatible with
  the identity and with composition.
* For pairwise disjoint open sets `U : ι → Opens M` (any index type): every smooth simplex of
  `⨆ i, U i` has connected image (the standard simplex is convex), hence lies in a single
  `U i` (`exists_forall_mem_of_smoothSimplex`). Restriction of cochains is therefore a linear
  isomorphism `C^k(⨆ i, U i) ≃ Π i, C^k(U i)` commuting with the coboundary
  (`sdjCochainEquiv`, `sdjRestrict_smoothCoboundary`; the inverse `sdjGlue` evaluates a simplex
  in the open set containing it), and in cohomology restriction gives
  `H^k(⨆ i, U i) ≃ Π i, H^k(U i)` (`sdjCohomologyEquiv`), natural under restriction to smaller
  disjoint open sets (`sdjCohomologyEquiv_naturality`); for a cover of `M`,
  `H^k(M) ≃ Π i, H^k(U i)` (`sdjCohomologyEquivOfCover`). The statement shapes mirror
  `djCohomologyEquiv` and friends for de Rham cohomology.
* The pullback `smoothCohomologyPullback` of `DeRhamHomNatural` equals `smoothCohomologyMap`,
  and the de Rham homomorphism `deRhamHom` commutes with the two disjoint-union isomorphisms
  (`sdjCohomologyEquiv_deRhamHom`, `sdjCohomologyEquivOfCover_deRhamHom`).
-/

noncomputable section
open Manifold CategoryTheory TopologicalSpace Function
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

/-! ### Functoriality of the induced map on smooth singular cohomology -/

section Functoriality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

theorem smoothCohomologyMap_comp (g : N → P) (hg : ContMDiff I' I'' ∞ g) (f : M → N)
    (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    smoothCohomologyMap (g ∘ f) (hg.comp hf) k =
      smoothCohomologyMap f hf k ∘ₗ smoothCohomologyMap g hg k := by
  apply LinearMap.ext
  intro x
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective k x
  rw [LinearMap.comp_apply, smoothCohomologyMap_smoothCocycleClass,
    smoothCohomologyMap_smoothCocycleClass, smoothCohomologyMap_smoothCocycleClass]
  rfl

theorem smoothCohomologyMap_id (k : ℕ) :
    smoothCohomologyMap (id : M → M) (contMDiff_id : ContMDiff I I ∞ id) k = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective k x
  rw [smoothCohomologyMap_smoothCocycleClass]
  rfl

theorem smoothCohomologyMap_congr {f f' : M → N} (hf : ContMDiff I I' ∞ f)
    (hf' : ContMDiff I I' ∞ f') (h : ∀ x, f x = f' x) (k : ℕ) :
    smoothCohomologyMap f hf k = smoothCohomologyMap f' hf' k := by
  obtain rfl : f = f' := funext h
  rfl

/-- Mutually inverse smooth maps induce inverse linear isomorphisms in smooth singular
cohomology. -/
def smoothCohomologyEquivOfInverse (f : M → N) (hf : ContMDiff I I' ∞ f) (g : N → M)
    (hg : ContMDiff I' I ∞ g) (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) (k : ℕ) :
    smoothSingularCohomology I' N k ≃ₗ[ℝ] smoothSingularCohomology I M k where
  toFun := smoothCohomologyMap f hf k
  invFun := smoothCohomologyMap g hg k
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv a := by
    have h := (smoothCohomologyMap_comp f hf g hg k).symm.trans
      ((smoothCohomologyMap_congr (hf.comp hg) contMDiff_id hfg k).trans
        (smoothCohomologyMap_id k))
    exact LinearMap.congr_fun h a
  right_inv b := by
    have h := (smoothCohomologyMap_comp g hg f hf k).symm.trans
      ((smoothCohomologyMap_congr (hg.comp hf) contMDiff_id hgf k).trans
        (smoothCohomologyMap_id k))
    exact LinearMap.congr_fun h b

theorem smoothCohomologyEquivOfInverse_apply (f : M → N) (hf : ContMDiff I I' ∞ f) (g : N → M)
    (hg : ContMDiff I' I ∞ g) (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) (k : ℕ)
    (c : smoothSingularCohomology I' N k) :
    smoothCohomologyEquivOfInverse f hf g hg hfg hgf k c = smoothCohomologyMap f hf k c :=
  rfl

/-- **Diffeomorphism invariance**: a diffeomorphism `Φ : M ≃ N` induces a linear isomorphism
`H^k(N) ≃ H^k(M)` of smooth singular cohomology, given by pullback along `Φ`. -/
def smoothCohomologyEquivOfDiffeomorph (Φ : M ≃ₘ⟮I, I'⟯ N) (k : ℕ) :
    smoothSingularCohomology I' N k ≃ₗ[ℝ] smoothSingularCohomology I M k :=
  smoothCohomologyEquivOfInverse Φ Φ.contMDiff Φ.symm Φ.symm.contMDiff Φ.apply_symm_apply
    Φ.symm_apply_apply k

theorem smoothCohomologyEquivOfDiffeomorph_apply (Φ : M ≃ₘ⟮I, I'⟯ N) (k : ℕ)
    (c : smoothSingularCohomology I' N k) :
    smoothCohomologyEquivOfDiffeomorph Φ k c = smoothCohomologyMap Φ Φ.contMDiff k c :=
  rfl

theorem smoothCohomologyEquivOfDiffeomorph_refl (k : ℕ) :
    smoothCohomologyEquivOfDiffeomorph (Diffeomorph.refl I M ∞) k = LinearEquiv.refl ℝ _ := by
  apply LinearEquiv.ext
  intro c
  exact LinearMap.congr_fun ((smoothCohomologyMap_congr _ contMDiff_id (fun _ => rfl) k).trans
    (smoothCohomologyMap_id k)) c

theorem smoothCohomologyEquivOfDiffeomorph_trans (Φ : M ≃ₘ⟮I, I'⟯ N) (Ψ : N ≃ₘ⟮I', I''⟯ P)
    (k : ℕ) :
    smoothCohomologyEquivOfDiffeomorph (Φ.trans Ψ) k =
      (smoothCohomologyEquivOfDiffeomorph Ψ k).trans (smoothCohomologyEquivOfDiffeomorph Φ k) := by
  apply LinearEquiv.ext
  intro c
  exact LinearMap.congr_fun ((smoothCohomologyMap_congr _ (Ψ.contMDiff.comp Φ.contMDiff)
    (fun _ => rfl) k).trans (smoothCohomologyMap_comp Ψ Ψ.contMDiff Φ Φ.contMDiff k)) c

end Functoriality

/-! ### Smooth singular cochains on a disjoint union of open sets -/

section DisjointUnion

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} (U : ι → Opens M)

/-- Restriction of smooth singular cochains from `⨆ i, U i` to each `U i`. -/
def sdjRestrict (k : ℕ) :
    SmoothCochain I (⨆ i, U i : Opens M) k →ₗ[ℝ] ∀ i, SmoothCochain I (U i) k :=
  LinearMap.pi fun i => smoothPullback (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k

theorem sdjRestrict_apply (k : ℕ) (c : SmoothCochain I (⨆ i, U i : Opens M) k) (i : ι) :
    sdjRestrict I U k c i =
      smoothPullback (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k c :=
  rfl

/-- Restriction of cochains commutes with the coboundary. -/
theorem sdjRestrict_smoothCoboundary (k : ℕ) (c : SmoothCochain I (⨆ i, U i : Opens M) k) :
    sdjRestrict I U (k + 1) (smoothCoboundary k c) =
      fun i => smoothCoboundary k (sdjRestrict I U k c i) :=
  rfl

variable {U}

private theorem sdj_eq_of_mem (hU : Pairwise (Disjoint on U)) {x : M} {i j : ι} (hi : x ∈ U i)
    (hj : x ∈ U j) : i = j := by
  by_contra hij
  have hx : x ∈ U i ⊓ U j := Opens.mem_inf.mpr ⟨hi, hj⟩
  rw [(hU hij).eq_bot] at hx
  simp at hx

/-- A smooth simplex of `⨆ i, U i` has connected image, so it lies in a single `U i`. -/
theorem exists_forall_mem_of_smoothSimplex (hU : Pairwise (Disjoint on U)) {k : ℕ}
    (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) : ∃ i, ∀ x, (σ.1 x : M) ∈ U i := by
  obtain ⟨i₀, hi₀⟩ := Opens.mem_iSup.1 (σ.1 ⟨0, zero_mem_stdSimplexAff k⟩).2
  refine ⟨i₀, fun x => ?_⟩
  have hpre : IsPreconnected (σ.extension '' stdSimplexAff k) :=
    (convex_stdSimplexAff k).isPreconnected.image _
      (σ.contMDiffOn_extension.continuousOn.mono σ.stdSimplexAff_subset_extensionDomain)
  have hu : IsOpen {y : (⨆ i, U i : Opens M) | (y : M) ∈ U i₀} :=
    (U i₀).isOpen.preimage continuous_subtype_val
  have hv : IsOpen {y : (⨆ i, U i : Opens M) | ∃ j ≠ i₀, (y : M) ∈ U j} := by
    have : {y : (⨆ i, U i : Opens M) | ∃ j ≠ i₀, (y : M) ∈ U j} =
        ⋃ j ∈ {j | j ≠ i₀}, Subtype.val ⁻¹' (U j : Set M) := by
      ext y
      simp
    rw [this]
    exact isOpen_biUnion fun j _ => (U j).isOpen.preimage continuous_subtype_val
  have huv : Disjoint {y : (⨆ i, U i : Opens M) | (y : M) ∈ U i₀}
      {y : (⨆ i, U i : Opens M) | ∃ j ≠ i₀, (y : M) ∈ U j} := by
    rw [Set.disjoint_left]
    rintro y hyu ⟨j, hj, hyj⟩
    exact hj (sdj_eq_of_mem hU hyj hyu)
  have hcov : σ.extension '' stdSimplexAff k ⊆ {y : (⨆ i, U i : Opens M) | (y : M) ∈ U i₀} ∪
      {y : (⨆ i, U i : Opens M) | ∃ j ≠ i₀, (y : M) ∈ U j} := by
    rintro _ ⟨z, -, rfl⟩
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (σ.extension z).2
    by_cases h : j = i₀
    · left
      subst h
      exact hj
    · right
      exact ⟨j, h, hj⟩
  have hne : (σ.extension '' stdSimplexAff k ∩
      {y : (⨆ i, U i : Opens M) | (y : M) ∈ U i₀}).Nonempty := by
    refine ⟨σ.extension 0, ⟨0, zero_mem_stdSimplexAff k, rfl⟩, ?_⟩
    show ((σ.extension 0 : (⨆ i, U i : Opens M)) : M) ∈ U i₀
    rw [σ.extension_apply ⟨0, zero_mem_stdSimplexAff k⟩]
    exact hi₀
  have hx := hpre.subset_left_of_subset_union hu hv huv hcov hne ⟨x.1, x.2, rfl⟩
  have hx' : ((σ.extension x : (⨆ i, U i : Opens M)) : M) ∈ U i₀ := hx
  rwa [σ.extension_apply x] at hx'

/-- A smooth simplex of `⨆ i, U i` with values in `U i`, as a smooth simplex of `U i`. -/
def sdjLift {k : ℕ} (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) (i : ι)
    (h : ∀ x, (σ.1 x : M) ∈ U i) : SmoothSimplex I (U i) k :=
  (σ.pushforward Subtype.val contMDiff_subtype_val).restrict (U i) h

theorem sdjLift_pushforward {k : ℕ} (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) (i : ι)
    (h : ∀ x, (σ.1 x : M) ∈ U i) :
    (sdjLift I σ i h).pushforward (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) = σ :=
  SmoothSimplex.ext fun _ => rfl

theorem sdjLift_of_pushforward {k : ℕ} {i : ι} (τ : SmoothSimplex I (U i) k)
    (h : ∀ x, ((τ.pushforward (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _)).1 x : M) ∈
      U i) :
    sdjLift I (τ.pushforward (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _)) i h = τ :=
  SmoothSimplex.ext fun _ => rfl

/-- The open set of the family containing a smooth simplex of `⨆ i, U i`. -/
def sdjIndex (hU : Pairwise (Disjoint on U)) {k : ℕ} (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) :
    ι :=
  (exists_forall_mem_of_smoothSimplex I hU σ).choose

theorem sdjIndex_spec (hU : Pairwise (Disjoint on U)) {k : ℕ}
    (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) : ∀ x, (σ.1 x : M) ∈ U (sdjIndex I hU σ) :=
  (exists_forall_mem_of_smoothSimplex I hU σ).choose_spec

theorem sdjIndex_eq (hU : Pairwise (Disjoint on U)) {k : ℕ}
    (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) {i : ι} (h : ∀ x, (σ.1 x : M) ∈ U i) :
    sdjIndex I hU σ = i :=
  sdj_eq_of_mem hU (sdjIndex_spec I hU σ ⟨0, zero_mem_stdSimplexAff k⟩)
    (h ⟨0, zero_mem_stdSimplexAff k⟩)

/-- Gluing a family of smooth cochains on the pairwise disjoint `U i` to a cochain on
`⨆ i, U i`: a simplex is evaluated in the unique `U i` containing it. -/
def sdjGlue (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    (∀ i, SmoothCochain I (U i) k) →ₗ[ℝ] SmoothCochain I (⨆ i, U i : Opens M) k where
  toFun a σ := a (sdjIndex I hU σ) (sdjLift I σ (sdjIndex I hU σ) (sdjIndex_spec I hU σ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sdjGlue_apply_of_forall_mem (hU : Pairwise (Disjoint on U)) {k : ℕ}
    (a : ∀ i, SmoothCochain I (U i) k) (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) (i : ι)
    (h : ∀ x, (σ.1 x : M) ∈ U i) : sdjGlue I hU k a σ = a i (sdjLift I σ i h) := by
  have key : ∀ (j : ι) (e : j = i) (hj : ∀ x, (σ.1 x : M) ∈ U j),
      a j (sdjLift I σ j hj) = a i (sdjLift I σ i h) := by
    intro j e hj
    subst e
    rfl
  exact key _ (sdjIndex_eq I hU σ h) _

theorem sdjRestrict_sdjGlue (hU : Pairwise (Disjoint on U)) (k : ℕ)
    (a : ∀ i, SmoothCochain I (U i) k) : sdjRestrict I U k (sdjGlue I hU k a) = a := by
  funext i τ
  have h : ∀ x, ((τ.pushforward (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _)).1 x :
      M) ∈ U i := fun x => (τ.1 x).2
  exact (sdjGlue_apply_of_forall_mem I hU a _ i h).trans
    (congrArg (a i) (sdjLift_of_pushforward I τ h))

theorem sdjGlue_sdjRestrict (hU : Pairwise (Disjoint on U)) (k : ℕ)
    (c : SmoothCochain I (⨆ i, U i : Opens M) k) : sdjGlue I hU k (sdjRestrict I U k c) = c := by
  funext σ
  change smoothPullback _ _ k c (sdjLift I σ (sdjIndex I hU σ) (sdjIndex_spec I hU σ)) = c σ
  rw [smoothPullback_apply, sdjLift_pushforward]

theorem sdjRestrict_injective (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    Function.Injective (sdjRestrict I U k) :=
  Function.LeftInverse.injective (sdjGlue_sdjRestrict I hU k)

/-- Smooth singular cochains on a disjoint union of open sets: restriction is a linear
isomorphism `C^k(⨆ i, U i) ≃ Π i, C^k(U i)` commuting with the coboundary. -/
def sdjCochainEquiv (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    SmoothCochain I (⨆ i, U i : Opens M) k ≃ₗ[ℝ] ∀ i, SmoothCochain I (U i) k :=
  LinearEquiv.ofLinearMap (sdjRestrict I U k) (sdjGlue I hU k)
    (LinearMap.ext fun a => sdjRestrict_sdjGlue I hU k a)
    (LinearMap.ext fun c => sdjGlue_sdjRestrict I hU k c)

theorem sdjCochainEquiv_apply (hU : Pairwise (Disjoint on U)) (k : ℕ)
    (c : SmoothCochain I (⨆ i, U i : Opens M) k) :
    sdjCochainEquiv I hU k c = sdjRestrict I U k c :=
  rfl

end DisjointUnion

/-! ### Smooth singular cohomology of a disjoint union of open sets -/

section Cohomology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} (U : ι → Opens M)

/-- Restriction in smooth singular cohomology `H^k(⨆ i, U i) → Π i, H^k(U i)`. -/
def sdjRestrictCoh (k : ℕ) :
    smoothSingularCohomology I (⨆ i, U i : Opens M) k →ₗ[ℝ]
      ∀ i, smoothSingularCohomology I (U i) k :=
  LinearMap.pi fun i =>
    smoothCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k

theorem sdjRestrictCoh_apply (k : ℕ) (c : smoothSingularCohomology I (⨆ i, U i : Opens M) k)
    (i : ι) :
    sdjRestrictCoh I U k c i =
      smoothCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k c :=
  rfl

variable {U}

theorem sdjRestrictCoh_smoothCocycleClass (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := (⨆ i, U i : Opens M)) k).ker) (i : ι) :
    sdjRestrictCoh I U k (smoothCocycleClass k α) i =
      smoothCocycleClass k
        (smoothPullbackCocycle (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k α) :=
  smoothCohomologyMap_smoothCocycleClass _ _ k α

theorem sdjRestrictCoh_surjective (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    Function.Surjective (sdjRestrictCoh I U k) := by
  intro c
  choose α hα using fun i => smoothCocycleClass_surjective (I := I) (M := U i) k (c i)
  have hglue := sdjRestrict_sdjGlue I hU k (fun i => (α i : SmoothCochain I (U i) k))
  have hβ : sdjGlue I hU k (fun i => (α i : SmoothCochain I (U i) k)) ∈
      (smoothCoboundary (I := I) (M := (⨆ i, U i : Opens M)) k).ker := by
    rw [LinearMap.mem_ker]
    apply sdjRestrict_injective I hU (k + 1)
    rw [map_zero, sdjRestrict_smoothCoboundary, hglue]
    funext i
    exact (α i).property
  refine ⟨smoothCocycleClass k ⟨_, hβ⟩, funext fun i => ?_⟩
  rw [sdjRestrictCoh_smoothCocycleClass, ← hα i]
  congr 1
  exact Subtype.ext (congrFun hglue i)

theorem sdjRestrictCoh_injective (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    Function.Injective (sdjRestrictCoh I U k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  obtain ⟨ζ, rfl⟩ := smoothCocycleClass_surjective (I := I) (M := (⨆ i, U i : Opens M)) k c
  have hres : ∀ i, smoothCocycleClass k (smoothPullbackCocycle (Opens.inclusion (le_iSup U i))
      (contMDiff_inclusion _) k ζ) = 0 := fun i =>
    (sdjRestrictCoh_smoothCocycleClass I k ζ i).symm.trans (congrFun hc i)
  cases k with
  | zero =>
    have h0 : (ζ : SmoothCochain I (⨆ i, U i : Opens M) 0) = 0 := by
      apply sdjRestrict_injective I hU 0
      rw [map_zero]
      funext i
      exact congrArg Subtype.val
        (smoothCocycleClass_zero_injective ((hres i).trans (map_zero _).symm))
    rw [show ζ = 0 from Subtype.ext h0, map_zero]
  | succ m =>
    have hex : ∀ i, ∃ γ : SmoothCochain I (U i) m,
        smoothCoboundary m γ = sdjRestrict I U (m + 1) ζ i := by
      intro i
      obtain ⟨γ, hγ⟩ := (smoothCocycleClass_eq_iff m _ 0).1 ((hres i).trans (map_zero _).symm)
      refine ⟨γ, hγ.trans ?_⟩
      rw [ZeroMemClass.coe_zero, sub_zero]
      rfl
    choose γ hγ using hex
    have hd : smoothCoboundary m (sdjGlue I hU m γ) =
        (ζ : SmoothCochain I (⨆ i, U i : Opens M) (m + 1)) := by
      apply sdjRestrict_injective I hU (m + 1)
      rw [sdjRestrict_smoothCoboundary, sdjRestrict_sdjGlue]
      funext i
      exact hγ i
    rw [← map_zero (smoothCocycleClass (I := I) (M := (⨆ i, U i : Opens M)) (m + 1))]
    refine (smoothCocycleClass_eq_iff m ζ 0).2 ⟨sdjGlue I hU m γ, hd.trans ?_⟩
    rw [ZeroMemClass.coe_zero, sub_zero]

/-- **Smooth singular cohomology of a disjoint union of open sets.** For pairwise disjoint
open sets `U i`, restriction gives a linear isomorphism `H^k(⨆ i, U i) ≃ Π i, H^k(U i)`. -/
def sdjCohomologyEquiv (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    smoothSingularCohomology I (⨆ i, U i : Opens M) k ≃ₗ[ℝ]
      ∀ i, smoothSingularCohomology I (U i) k :=
  LinearEquiv.ofBijective (sdjRestrictCoh I U k)
    ⟨sdjRestrictCoh_injective I hU k, sdjRestrictCoh_surjective I hU k⟩

theorem sdjCohomologyEquiv_apply (hU : Pairwise (Disjoint on U)) (k : ℕ)
    (c : smoothSingularCohomology I (⨆ i, U i : Opens M) k) (i : ι) :
    sdjCohomologyEquiv I hU k c i =
      smoothCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k c :=
  rfl

/-- Naturality of the restriction map under restriction to smaller open sets `V i ≤ U i`. -/
theorem sdjRestrictCoh_naturality {V : ι → Opens M} (hVU : ∀ i, V i ≤ U i) (k : ℕ)
    (c : smoothSingularCohomology I (⨆ i, U i : Opens M) k) (i : ι) :
    sdjRestrictCoh I V k (smoothCohomologyMap (Opens.inclusion (iSup_mono hVU))
        (contMDiff_inclusion _) k c) i =
      smoothCohomologyMap (Opens.inclusion (hVU i)) (contMDiff_inclusion _) k
        (sdjRestrictCoh I U k c i) := by
  have h1 := LinearMap.congr_fun (smoothCohomologyMap_comp (Opens.inclusion (iSup_mono hVU))
    (contMDiff_inclusion _) (Opens.inclusion (le_iSup V i)) (contMDiff_inclusion _) k) c
  have h2 := LinearMap.congr_fun (smoothCohomologyMap_comp (Opens.inclusion (le_iSup U i))
    (contMDiff_inclusion _) (Opens.inclusion (hVU i)) (contMDiff_inclusion _) k) c
  have h3 := LinearMap.congr_fun (smoothCohomologyMap_congr
    ((contMDiff_inclusion (iSup_mono hVU)).comp (contMDiff_inclusion (le_iSup V i)))
    ((contMDiff_inclusion (le_iSup U i)).comp (contMDiff_inclusion (hVU i))) (fun _ => rfl) k) c
  exact h1.symm.trans (h3.trans h2)

/-- Naturality of `sdjCohomologyEquiv` under restriction to smaller pairwise disjoint open sets
`V i ≤ U i`. -/
theorem sdjCohomologyEquiv_naturality (hU : Pairwise (Disjoint on U)) {V : ι → Opens M}
    (hV : Pairwise (Disjoint on V)) (hVU : ∀ i, V i ≤ U i) (k : ℕ)
    (c : smoothSingularCohomology I (⨆ i, U i : Opens M) k) (i : ι) :
    sdjCohomologyEquiv I hV k (smoothCohomologyMap (Opens.inclusion (iSup_mono hVU))
        (contMDiff_inclusion _) k c) i =
      smoothCohomologyMap (Opens.inclusion (hVU i)) (contMDiff_inclusion _) k
        (sdjCohomologyEquiv I hU k c i) :=
  sdjRestrictCoh_naturality I hVU k c i

end Cohomology

/-! ### A manifold that is a disjoint union of open sets -/

section Cover

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- `H(M) ≃ H(⊤)` for the open submanifold `⊤ : Opens M`. -/
def sTopCohomologyEquiv (k : ℕ) :
    smoothSingularCohomology I M k ≃ₗ[ℝ] smoothSingularCohomology I (⊤ : Opens M) k :=
  smoothCohomologyEquivOfInverse (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val
    (fun x => (⟨x, Opens.mem_top x⟩ : (⊤ : Opens M)))
    ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id) (fun _ => rfl) (fun _ => rfl) k

/-- `H(W) ≃ H(W')` for equal open sets `W = W'`. -/
def sOpensEqCohomologyEquiv {W W' : Opens M} (h : W = W') (k : ℕ) :
    smoothSingularCohomology I W' k ≃ₗ[ℝ] smoothSingularCohomology I W k :=
  smoothCohomologyEquivOfInverse (Opens.inclusion h.le) (contMDiff_inclusion _)
    (Opens.inclusion h.ge) (contMDiff_inclusion _) (fun _ => rfl) (fun _ => rfl) k

variable {ι : Type*} {U : ι → Opens M}

/-- **Smooth singular cohomology of a manifold that is a disjoint union of open sets.** If the
pairwise disjoint open sets `U i` cover `M`, restriction gives `H^k(M) ≃ Π i, H^k(U i)`. -/
def sdjCohomologyEquivOfCover (hU : Pairwise (Disjoint on U)) (hcov : ⨆ i, U i = ⊤) (k : ℕ) :
    smoothSingularCohomology I M k ≃ₗ[ℝ] ∀ i, smoothSingularCohomology I (U i) k :=
  (sTopCohomologyEquiv I k).trans
    ((sOpensEqCohomologyEquiv I hcov k).trans (sdjCohomologyEquiv I hU k))

theorem sdjCohomologyEquivOfCover_apply (hU : Pairwise (Disjoint on U))
    (hcov : ⨆ i, U i = ⊤) (k : ℕ) (c : smoothSingularCohomology I M k) (i : ι) :
    sdjCohomologyEquivOfCover I hU hcov k c i =
      smoothCohomologyMap (Subtype.val : U i → M) contMDiff_subtype_val k c := by
  have h1 := LinearMap.congr_fun (smoothCohomologyMap_comp (Subtype.val : (⊤ : Opens M) → M)
    contMDiff_subtype_val (Opens.inclusion hcov.le) (contMDiff_inclusion _) k) c
  have h2 := LinearMap.congr_fun (smoothCohomologyMap_comp
    (Subtype.val ∘ Opens.inclusion hcov.le) (contMDiff_subtype_val.comp (contMDiff_inclusion _))
    (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k) c
  have h3 := LinearMap.congr_fun (smoothCohomologyMap_congr
    ((contMDiff_subtype_val.comp (contMDiff_inclusion hcov.le)).comp
      (contMDiff_inclusion (le_iSup U i))) (contMDiff_subtype_val : ContMDiff I I ∞
        (Subtype.val : U i → M)) (fun _ => rfl) k) c
  refine (congrArg (smoothCohomologyMap (Opens.inclusion (le_iSup U i))
    (contMDiff_inclusion _) k) h1.symm).trans ?_
  exact h2.symm.trans h3

end Cover

/-! ### Compatibility with the de Rham homomorphism -/

section DeRham

open DifferentialGeometry DifferentialGeometry.DifferentialForm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type v} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type w} [TopologicalSpace N] [ChartedSpace G N]

/-- The pullback `smoothCohomologyPullback` on smooth singular cohomology (defined through the
map of cochain complexes) agrees with `smoothCohomologyMap`. -/
theorem smoothCohomologyPullback_eq_smoothCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f)
    (k : ℕ) : smoothCohomologyPullback f hf k = smoothCohomologyMap f hf k := by
  apply LinearMap.ext
  intro x
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective k x
  rw [smoothCohomologyPullback_smoothCocycleClass, smoothCohomologyMap_smoothCocycleClass]
  rfl

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [BoundarylessManifold I M]
  [BoundarylessManifold J N]

/-- Naturality of the de Rham homomorphism, stated with `smoothCohomologyMap`. -/
theorem deRhamHom_pullbackCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : deRhamCohomology (IM := J) (M := N) k) :
    deRhamHom k (pullbackCohomologyMap f hf k c) =
      smoothCohomologyMap f hf k (deRhamHom k c) := by
  rw [deRhamHom_naturality, smoothCohomologyPullback_eq_smoothCohomologyMap]

end DeRham

section DeRhamDisjointUnion

open DifferentialGeometry DifferentialGeometry.DifferentialForm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {ι : Type*} {U : ι → Opens M}

/-- The de Rham homomorphism commutes with the disjoint-union isomorphisms of de Rham and of
smooth singular cohomology. -/
theorem sdjCohomologyEquiv_deRhamHom (hU : Pairwise (Disjoint on U)) (n : ℕ)
    (c : deRhamCohomology (IM := I) (M := (⨆ i, U i : Opens M)) n) :
    sdjCohomologyEquiv I hU n (deRhamHom n c) =
      fun i => deRhamHom n (djCohomologyEquiv I hU n c i) := by
  funext i
  exact (deRhamHom_pullbackCohomologyMap (Opens.inclusion (le_iSup U i))
    (contMDiff_inclusion _) n c).symm

/-- The de Rham homomorphism commutes with the disjoint-union isomorphisms, as an equality of
linear maps. -/
theorem sdjCohomologyEquiv_comp_deRhamHom (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    (sdjCohomologyEquiv I hU n).toLinearMap ∘ₗ deRhamHom n =
      (LinearMap.pi fun i => deRhamHom n ∘ₗ LinearMap.proj i) ∘ₗ
        (djCohomologyEquiv I hU n).toLinearMap :=
  LinearMap.ext fun c => sdjCohomologyEquiv_deRhamHom I hU n c

/-- The de Rham homomorphism commutes with the isomorphisms for a manifold that is a disjoint
union of open sets. -/
theorem sdjCohomologyEquivOfCover_deRhamHom (hU : Pairwise (Disjoint on U))
    (hcov : ⨆ i, U i = ⊤) (n : ℕ) (c : deRhamCohomology (IM := I) (M := M) n) :
    sdjCohomologyEquivOfCover I hU hcov n (deRhamHom n c) =
      fun i => deRhamHom n (djCohomologyEquivOfCover I hU hcov n c i) := by
  funext i
  rw [sdjCohomologyEquivOfCover_apply, djCohomologyEquivOfCover_apply]
  exact (deRhamHom_pullbackCohomologyMap (Subtype.val : U i → M) contMDiff_subtype_val n c).symm

end DeRhamDisjointUnion

end IndexTheory.DeRham
