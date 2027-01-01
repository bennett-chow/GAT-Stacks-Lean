import IndexTheory.DeRham.RelativeFundamentalIntegral
import IndexTheory.Topology.InteriorCohomology
import IndexTheory.DeRham.SSetCohomologyMap

/-!
# The boundary signature as a de Rham wedge pairing

For a compact oriented 4-manifold `K` with boundary and `U = int K`:

* `compactSupportImage K`: the de Rham classes on `U` of compactly supported closed 2-forms
  (the image of `H²_c(U) → H²_dR(U)`); `mem_compactSupportImage_iff` says every element is such
  a class.
* `compactSupportImageEquiv`: its identification with `image(H²(K, ∂K; ℝ) → H²(K; ℝ))`.
* `deRhamWedgeForm o`: the wedge pairing; `deRhamWedgeForm_apply` gives
  `[α], [β] ↦ ∫_U α ∧ β`, and `deRhamWedgeForm_unique` says this formula determines it.
* `boundarySignature_eq_deRhamWedgeForm`: `boundarySignature o` is the signature of
  `deRhamWedgeForm o`.
-/

noncomputable section

namespace IndexTheory.DeRham

open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair IndexTheory.Topology
open scoped Manifold ContDiff Simplicial _root_.Topology

section PullbackId

theorem ssetCohomologyPullback_map_id (X : TopCat.{0}) (k : ℕ)
    (y : ssetCohomology (TopCat.toSSet.obj X) k) :
    ssetCohomologyPullback (TopCat.toSSet.map (𝟙 X)) k y = y := by
  rw [CategoryTheory.Functor.map_id, ssetCohomologyPullback_id]

theorem toAbsolute_pullback_pairMap_id {X : TopCat.{0}} {A B : Set X}
    (h : MapsTo (𝟙 X) A B) (k : ℕ) (x : ssetRelativeCohomology (pair X B) k) :
    ssetRelativeToAbsoluteCohomology (pair X A) k
        (ssetRelativeCohomologyPullback (pairMap (𝟙 X) h) k x) =
      ssetRelativeToAbsoluteCohomology (pair X B) k x := by
  rw [ssetRelativeToAbsoluteCohomology_natural]
  exact ssetCohomologyPullback_map_id X k _

end PullbackId

section DeRhamSignature

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]

attribute [local instance] interiorOpensChartedSpace

local instance interiorOpens_isManifoldSig :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
  DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞

local instance interiorOpens_sigmaCompactSig :
    SigmaCompactSpace (interiorOpens (n := 3) (M := K)) :=
  sigmaCompactSpace_opens (𝓡∂ 4) _

variable (K) in
/-- `H^k_dR(int K) ≃ H^k(K; ℝ)`: de Rham theorem on the interior followed by the inverse of the
(bijective) restriction `H^k(K; ℝ) → H^k(int K; ℝ)`. -/
def interiorDeRhamEquiv (k : ℕ) :
    deRhamCohomology (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K)) k
      ≃ₗ[ℝ] ssetCohomology (TopCat.toSSet.obj (TopCat.of K)) k :=
  (deRhamSingularEquivSigmaCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (M := interiorOpens (n := 3) (M := K)) k).trans
    (LinearEquiv.ofBijective _ (bijective_ssetCohomologyPullback_interior (n := 3) (K := K) k)).symm

theorem pullback_interiorDeRhamEquiv (k : ℕ)
    (c : deRhamCohomology (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K)) k) :
    ssetCohomologyPullback (TopCat.toSSet.map (interiorIncl (n := 3) (K := K))) k
        (interiorDeRhamEquiv K k c) =
      deRhamSingularEquivSigmaCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) k c :=
  (LinearEquiv.ofBijective _ (bijective_ssetCohomologyPullback_interior (n := 3) (K := K) k)).apply_symm_apply _

variable (K) in
/-- The de Rham classes on `int K` of compactly supported closed 2-forms: the image of
`H²_c(int K) → H²_dR(int K)`. -/
def compactSupportImage :
    Submodule ℝ (deRhamCohomology (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K)) 2) :=
  Submodule.span ℝ (compactSupportClasses K 2)

omit [T2Space K] [CompactSpace K] in
theorem mem_compactSupportImage_of_compact
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) 2)
    (hα : α ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))) 2)
    (hαc : IsCompact (closure {x | α x ≠ 0})) :
    cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))) 2 ⟨α, hα⟩ ∈ compactSupportImage K :=
  Submodule.subset_span ⟨α, hα, hαc, rfl⟩

theorem image_interiorDeRhamEquiv :
    (interiorDeRhamEquiv K 2) '' compactSupportClasses K 2 =
      Set.range (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2) := by
  have hinj := (bijective_ssetCohomologyPullback_interior (n := 3) (K := K) 2).1
  have h := image_compactSupportClasses (n := 3) (K := K) 2
  ext y
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hD : deRhamSingularEquivSigmaCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2 c ∈
        ssetCohomologyPullback (TopCat.toSSet.map (interiorIncl (n := 3) (K := K))) 2 ''
          Set.range (ssetRelativeToAbsoluteCohomology
            (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2) := h ▸ ⟨c, hc, rfl⟩
    obtain ⟨z, ⟨x, rfl⟩, hz⟩ := hD
    refine ⟨x, hinj ?_⟩
    exact hz.trans (pullback_interiorDeRhamEquiv 2 c).symm
  · rintro ⟨x, rfl⟩
    have hD : ssetCohomologyPullback (TopCat.toSSet.map (interiorIncl (n := 3) (K := K))) 2
        (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x) ∈
        deRhamSingularEquivSigmaCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (M := interiorOpens (n := 3) (M := K)) 2 '' compactSupportClasses K 2 :=
      h.symm ▸ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨c, hc, hcx⟩ := hD
    refine ⟨c, hc, hinj ?_⟩
    exact (pullback_interiorDeRhamEquiv 2 c).trans hcx

theorem map_compactSupportImage :
    (compactSupportImage K).map (interiorDeRhamEquiv K 2).toLinearMap =
      LinearMap.range (ssetRelativeToAbsoluteCohomology
        (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2) := by
  rw [compactSupportImage, Submodule.map_span]
  change Submodule.span ℝ ((interiorDeRhamEquiv K 2) '' compactSupportClasses K 2) = _
  rw [image_interiorDeRhamEquiv, ← LinearMap.coe_range]
  exact Submodule.span_eq _

/-- Every element of `compactSupportImage K` is the class of a compactly supported closed form. -/
theorem mem_compactSupportImage_iff
    (c : deRhamCohomology (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K)) 2) :
    c ∈ compactSupportImage K ↔ c ∈ compactSupportClasses K 2 := by
  constructor
  · intro hc
    have h1 : interiorDeRhamEquiv K 2 c ∈ Set.range (ssetRelativeToAbsoluteCohomology
        (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2) := by
      rw [← LinearMap.coe_range, ← map_compactSupportImage]
      exact ⟨c, hc, rfl⟩
    rw [← image_interiorDeRhamEquiv] at h1
    obtain ⟨c', hc', he⟩ := h1
    rw [← (interiorDeRhamEquiv K 2).injective he]
    exact hc'
  · exact fun h => Submodule.subset_span h

variable (K) in
/-- The identification of `image(H²_c(int K) → H²_dR(int K))` with
`image(H²(K, ∂K; ℝ) → H²(K; ℝ))`. -/
def compactSupportImageEquiv :
    compactSupportImage K ≃ₗ[ℝ] LinearMap.range (ssetRelativeToAbsoluteCohomology
      (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2) :=
  ((interiorDeRhamEquiv K 2).submoduleMap (compactSupportImage K)).trans
    (LinearEquiv.ofEq _ _ map_compactSupportImage)

theorem compactSupportImageEquiv_coe (c : compactSupportImage K) :
    (compactSupportImageEquiv K c).1 = interiorDeRhamEquiv K 2 c.1 :=
  rfl

/-- **The wedge pairing on compactly supported classes**, transported from the image cup
pairing; `deRhamWedgeForm_apply` shows it is `(α, β) ↦ ∫_{int K} α ∧ β`. -/
def deRhamWedgeForm (o : ManifoldOrientation (𝓡∂ 4) K 4) :
    LinearMap.BilinForm ℝ (compactSupportImage K) :=
  (ssetImageCupPairing (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2
    (realRelativeFundamentalClass (n := 3) o)).compl₁₂
    (compactSupportImageEquiv K).toLinearMap (compactSupportImageEquiv K).toLinearMap

/-- **The boundary signature is the signature of the wedge pairing on compactly supported
de Rham classes of the interior.** -/
theorem boundarySignature_eq_deRhamWedgeForm (o : ManifoldOrientation (𝓡∂ 4) K 4) :
    boundarySignature o =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamWedgeForm o)) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamWedgeForm o)) := by
  have he : QuadraticMap.Equivalent (LinearMap.BilinMap.toQuadraticMap (deRhamWedgeForm o))
      (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 (realRelativeFundamentalClass (n := 3) o))) :=
    ⟨{ compactSupportImageEquiv K with map_app' := fun _ => rfl }⟩
  unfold boundarySignature
  rw [he.sigPos_eq, he.sigNeg_eq]

/-- **Cup product of compactly supported classes is the wedge integral.** If `x₁, x₂ ∈ H²(K, ∂K)`
map to the classes of the closed 2-forms `α, β` on `int K` (with `α` compactly supported), then
`⟨x₁ ⌣ x₂, [K, ∂K]⟩ = ∫_{int K} α ∧ β`. -/
theorem pairing_cup_eq_integral_wedge (o : ManifoldOrientation (𝓡∂ 4) K 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
    (α β : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) 2)
    (hα : α ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))) 2)
    (hβ : β ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))) 2)
    (hαc : IsCompact (closure {x | α x ≠ 0}))
    (x₁ x₂ : ssetRelativeCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2)
    (h₁ : ssetRelativeToAbsoluteCohomology _ 2 x₁ = interiorDeRhamEquiv K 2
      (cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (M := interiorOpens (n := 3) (M := K))) 2 ⟨α, hα⟩))
    (h₂ : ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x₂ = interiorDeRhamEquiv K 2
      (cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (M := interiorOpens (n := 3) (M := K))) 2 ⟨β, hβ⟩)) :
    ssetRelativeKroneckerPairing (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) (2 * 2)
        (ssetRelativeCohomologyCup _ 2 2 (2 * 2) (by omega) x₁
          (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x₂))
        (realRelativeFundamentalClass (n := 3) o) =
      integralTopForm g (interiorOrientation o) (DifferentialForm.wedge (k := 2) (l := 2) α β) := by
  classical
  have : LocallyCompactSpace (interiorOpens (n := 3) (M := K)) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) _
  set C := closure {x | α x ≠ 0} with hCdef
  obtain ⟨C', hC'c, hCC'⟩ := exists_compact_superset hαc
  have hBo : IsOpen ((Subtype.val '' C')ᶜ : Set K) :=
    (hC'c.image continuous_subtype_val).isClosed.isOpen_compl
  have hbd : (𝓡∂ 4).boundary K ⊆ (Subtype.val '' C')ᶜ := by
    rintro y hy ⟨z, -, rfl⟩
    exact z.2 hy
  let A := interiorPreimageOpens 3 hBo
  have hAC' : ∀ y : interiorOpens (n := 3) (M := K), y ∈ (A : Set _) → y ∉ C' :=
    fun y hy hyC => hy ⟨y, hyC, rfl⟩
  have hvan : ∀ y : interiorOpens (n := 3) (M := K), y ∈ A → α y = 0 := fun y hy =>
    eq_zero_of_not_mem_formTSupport fun h => hAC' y hy (interior_subset (hCC' h))
  have hCB : Disjoint C (closure (Subtype.val ⁻¹' (Subtype.val '' C')ᶜ)) := by
    have hcl : closure (Subtype.val ⁻¹' (Subtype.val '' C')ᶜ :
        Set (interiorOpens (n := 3) (M := K))) ⊆ (interior C')ᶜ :=
      closure_minimal (fun y hy hyi => hAC' y hy (interior_subset hyi))
        isOpen_interior.isClosed_compl
    exact Set.disjoint_left.mpr fun y hy hy' => hcl hy' (hCC' hy)
  let Copen : Opens (interiorOpens (n := 3) (M := K)) := ⟨Cᶜ, isClosed_closure.isOpen_compl⟩
  have hsupp : formTSupport (DifferentialForm.wedge (k := 2) (l := 2) α β) ⊆ C := by
    have hw := wedge_vanish_of_vanish 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Copen α β
      (fun y hy => eq_zero_of_not_mem_formTSupport hy)
    exact closure_minimal (fun y hy => by
      by_contra hyC
      exact hy (hw y hyC)) isClosed_closure
  let ρ := relDeRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) A 2 (cocomplexCycleClass _ 2
    ⟨_, relCone_mem_cocycles_of_vanish 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) A 2 α hα hvan⟩)
  obtain ⟨xB, hxB⟩ := (bijective_pullback_interiorIncl hBo hbd 2).2 ρ
  have hbd' : MapsTo (𝟙 (TopCat.of K)) ((𝓡∂ 4).boundary K) (Subtype.val '' C')ᶜ :=
    fun _ h => hbd h
  let x' := ssetRelativeCohomologyPullback (pairMap (𝟙 (TopCat.of K)) hbd') 2 xB
  -- the restriction of `xB` to the interior is the class of `α`
  have hxBabs : ssetCohomologyPullback (TopCat.toSSet.map (interiorIncl (n := 3) (K := K))) 2
      (ssetRelativeToAbsoluteCohomology _ 2 xB) =
      deRhamSingularEquivSigmaCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2
        (cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
          (M := interiorOpens (n := 3) (M := K))) 2 ⟨α, hα⟩) := by
    refine (ssetRelativeToAbsoluteCohomology_natural (pairMap (interiorIncl (n := 3) (K := K))
      (show MapsTo (interiorIncl (n := 3) (K := K)) ((A : Opens _) : Set _)
        (Subtype.val '' C')ᶜ from fun _ h => h)) 2 xB).symm.trans ?_
    rw [hxB, relDeRhamEquiv_toAbsolute, homologyMap_cocomplexCycleClass]
    rfl
  have habs : ssetRelativeToAbsoluteCohomology _ 2 x' = ssetRelativeToAbsoluteCohomology _ 2 x₁ := by
    apply (bijective_ssetCohomologyPullback_interior (n := 3) (K := K) 2).1
    rw [toAbsolute_pullback_pairMap_id, h₁]
    exact hxBabs.trans (pullback_interiorDeRhamEquiv 2 _).symm
  have hcup : ssetRelativeCohomologyCup _ 2 2 (2 * 2) (by omega) x₁
      (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x₂) =
      ssetRelativeCohomologyCup _ 2 2 (2 * 2) (by omega) x'
        (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x₂) := by
    have h0 := ssetRelativeCohomologyCup_eq_zero_of_toAbsolute_eq_zero_left
      (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 2 (2 * 2) (by omega) (x₁ - x')
      (by rw [map_sub, habs, sub_self]) x₂
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  let X4 := ssetRelativeCohomologyCup (pair (TopCat.of K) (Subtype.val '' C')ᶜ) 2 2 (2 * 2)
    (by omega) xB (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x₂)
  have hX : ssetRelativeCohomologyPullback (pairMap (𝟙 (TopCat.of K)) hbd') (2 * 2) X4 =
      ssetRelativeCohomologyCup _ 2 2 (2 * 2) (by omega) x'
        (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x₂) := by
    refine (ssetRelativeCohomologyPullback_cup (pairMap (𝟙 (TopCat.of K)) hbd') 2 2 (2 * 2)
      (by omega) xB _).trans ?_
    congr 1
    exact ssetCohomologyPullback_map_id (TopCat.of K) 2 _
  have hβabs : ssetCohomologyPullback (TopCat.toSSet.map (interiorIncl (n := 3) (K := K))) 2
      (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x₂) =
      deRhamSingularEquivSigmaCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2
        (cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
          (M := interiorOpens (n := 3) (M := K))) 2 ⟨β, hβ⟩) := by
    rw [h₂]
    exact pullback_interiorDeRhamEquiv 2 _
  have hres : ssetRelativeCohomologyPullback (pairMap (interiorIncl (n := 3) (K := K))
      (show MapsTo (interiorIncl (n := 3) (K := K)) ((A : Opens _) : Set _)
        (Subtype.val '' C')ᶜ from fun _ h => h)) (3 + 1) X4 =
      relDeRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) A (3 + 1)
        (topRelClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOrientation o) A
          (DifferentialForm.wedge (k := 2) (l := 2) α β)
          (fun _ hy hyB => Set.disjoint_left.mp hCB (hsupp hy) (subset_closure hyB))) := by
    change ssetRelativeCohomologyPullback _ (2 * 2) X4 = _
    refine (ssetRelativeCohomologyPullback_cup _ 2 2 (2 * 2) (by omega) xB _).trans ?_
    rw [hxB]
    change ssetRelativeCohomologyCup _ 2 2 (2 * 2) _ ρ
      (ssetCohomologyPullback (TopCat.toSSet.map (interiorIncl (n := 3) (K := K))) 2
        (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2 x₂)) = _
    rw [hβabs]
    exact (relDeRhamEquiv_wedge 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) A (p := 1) (q := 1) α hα hvan
      β hβ).symm
  have hfin := pairing_relFundClass_eq_integral o g hBo hbd (DifferentialForm.wedge (k := 2) (l := 2) α β)
    hαc hCB hsupp X4 hres
  rw [hcup, ← hX]
  exact hfin

/-- **The wedge pairing formula**: on classes of compactly supported closed 2-forms,
`deRhamWedgeForm o [α] [β] = ∫_{int K} α ∧ β`. -/
theorem deRhamWedgeForm_apply (o : ManifoldOrientation (𝓡∂ 4) K 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
    (α β : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) 2)
    (hα : α ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))) 2)
    (hβ : β ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))) 2)
    (hαc : IsCompact (closure {x | α x ≠ 0})) (hβc : IsCompact (closure {x | β x ≠ 0})) :
    deRhamWedgeForm o ⟨_, mem_compactSupportImage_of_compact α hα hαc⟩
        ⟨_, mem_compactSupportImage_of_compact β hβ hβc⟩ =
      integralTopForm g (interiorOrientation o) (DifferentialForm.wedge (k := 2) (l := 2) α β) := by
  obtain ⟨x₁, h₁⟩ := (compactSupportImageEquiv K
    ⟨_, mem_compactSupportImage_of_compact α hα hαc⟩).2
  obtain ⟨x₂, h₂⟩ := (compactSupportImageEquiv K
    ⟨_, mem_compactSupportImage_of_compact β hβ hβc⟩).2
  have e₁ : compactSupportImageEquiv K ⟨_, mem_compactSupportImage_of_compact α hα hαc⟩ =
      (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2).rangeRestrict
        x₁ := Subtype.ext h₁.symm
  have e₂ : compactSupportImageEquiv K ⟨_, mem_compactSupportImage_of_compact β hβ hβc⟩ =
      (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) 2).rangeRestrict
        x₂ := Subtype.ext h₂.symm
  change ssetImageCupPairing _ 2 _ (compactSupportImageEquiv K _)
    (compactSupportImageEquiv K _) = _
  rw [e₁, e₂, ssetImageCupPairing_rangeRestrict]
  exact pairing_cup_eq_integral_wedge o g α β hα hβ hαc x₁ x₂ h₁ h₂

/-- `deRhamWedgeForm` is the only bilinear form on `compactSupportImage K` given by
`(α, β) ↦ ∫_{int K} α ∧ β` on compactly supported representatives. -/
theorem deRhamWedgeForm_unique (o : ManifoldOrientation (𝓡∂ 4) K 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
    (B : LinearMap.BilinForm ℝ (compactSupportImage K))
    (hB : ∀ (α β : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (interiorOpens (n := 3) (M := K)) 2)
      (hα : α ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (M := interiorOpens (n := 3) (M := K))) 2)
      (hβ : β ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (M := interiorOpens (n := 3) (M := K))) 2)
      (hαc : IsCompact (closure {x | α x ≠ 0})) (hβc : IsCompact (closure {x | β x ≠ 0})),
      B ⟨_, mem_compactSupportImage_of_compact α hα hαc⟩
          ⟨_, mem_compactSupportImage_of_compact β hβ hβc⟩ =
        integralTopForm g (interiorOrientation o) (DifferentialForm.wedge (k := 2) (l := 2) α β)) :
    B = deRhamWedgeForm o := by
  refine LinearMap.ext₂ fun a b => ?_
  obtain ⟨α, hα, hαc, ha⟩ := (mem_compactSupportImage_iff a.1).mp a.2
  obtain ⟨β, hβ, hβc, hb⟩ := (mem_compactSupportImage_iff b.1).mp b.2
  have ea : a = ⟨_, mem_compactSupportImage_of_compact α hα hαc⟩ := Subtype.ext ha.symm
  have eb : b = ⟨_, mem_compactSupportImage_of_compact β hβ hβc⟩ := Subtype.ext hb.symm
  rw [ea, eb, hB α β hα hβ hαc hβc, deRhamWedgeForm_apply o g α β hα hβ hαc hβc]

end DeRhamSignature

end IndexTheory.DeRham
