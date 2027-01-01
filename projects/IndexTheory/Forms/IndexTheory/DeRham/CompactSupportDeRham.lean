import IndexTheory.DeRham.RelativeDeRham
import IndexTheory.DeRham.CompactSupportCutoff

/-!
# Compactly supported forms and relative cohomology

For a compact manifold with boundary `K` with interior `U`: the relative de Rham isomorphism is
compatible with the maps to absolute cohomology (`relDeRhamEquiv_toAbsolute`), and the de Rham
classes on `U` of closed forms with compact support are exactly the pullbacks to `U` of the image
of `H(K, ∂K; ℝ) → H(K; ℝ)` (`image_compactSupportClasses`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section RelativeToAbsolute

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] (A : Opens M)

theorem homologyMap_comp_apply' {X Y Z : CochainComplex (ModuleCat.{0} ℝ) ℕ} (f : X ⟶ Y)
    (g : Y ⟶ Z) (n : ℕ) (v : X.homology n) :
    (HomologicalComplex.homologyMap (f ≫ g) n).hom v =
      (HomologicalComplex.homologyMap g n).hom ((HomologicalComplex.homologyMap f n).hom v) := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

/-- **The relative de Rham isomorphism is compatible with forgetting to absolute cohomology**:
`relative → absolute` on the singular side corresponds to the projection `(ω, η) ↦ ω` of the
relative de Rham complex. -/
theorem relDeRhamEquiv_toAbsolute (n : ℕ) (x : (relCone (formRestrictHom I M A)).homology n) :
    ssetRelativeToAbsoluteCohomology (pair (TopCat.of M) (A : Set M)) n (relDeRhamEquiv I A n x) =
      deRhamSingularEquivSigmaCompact I n
        ((HomologicalComplex.homologyMap (relConeFst (formRestrictHom I M A)) n).hom x) := by
  apply (singularToSmoothCohomology_bijective_of_sigmaCompact I n).1
  refine Eq.trans ?_ (singularToSmoothCohomology_deRhamSingularEquivSigmaCompact I n _).symm
  have h0 : singularToSmoothCohomology I M n (ssetRelativeToAbsoluteCohomology
      (pair (TopCat.of M) (A : Set M)) n (relDeRhamEquiv I A n x)) =
      (HomologicalComplex.homologyMap (ssetRelativeCochainInclusion
        (pair (TopCat.of M) (A : Set M)) ≫ singularToSmoothCochainHom I M) n).hom
        (relDeRhamEquiv I A n x) :=
    (homologyMap_singularToSmoothCochainHom I n _).symm.trans (homologyMap_comp_apply' _ _ n _).symm
  refine h0.trans ?_
  have hchain : ssetRelativeCochainInclusion (pair (TopCat.of M) (A : Set M)) ≫
      singularToSmoothCochainHom I M =
      kerToRelCone (ssetRelativeCochainInclusion (pair (TopCat.of M) (A : Set M)))
        (singularRestrictHom M A) (relativeInclusion_comp_singularRestrictHom A) ≫
      relConeMap (singularToSmoothCochainHom I M) (singularToSmoothCochainHom I A)
        (singular_restrict_square I A) ≫ relConeFst (smoothRestrictHom I M A) := rfl
  have hchain2 : relConeFst (formRestrictHom I M A) ≫ deRhamCochainHom I M =
      relConeMap (deRhamCochainHom I M) (deRhamCochainHom I A) (deRham_restrict_square I A) ≫
        relConeFst (smoothRestrictHom I M A) := rfl
  have e3y : (HomologicalComplex.homologyMap (kerToRelCone (ssetRelativeCochainInclusion
      (pair (TopCat.of M) (A : Set M))) (singularRestrictHom M A)
      (relativeInclusion_comp_singularRestrictHom A)) n).hom (relDeRhamEquiv I A n x) =
      (LinearEquiv.ofBijective _ (relCone_singular_bijective I A n)).symm
        ((LinearEquiv.ofBijective _ (relCone_deRham_bijective I A n)) x) :=
    (LinearEquiv.ofBijective _ (relCone_kernel_bijective A n)).apply_symm_apply _
  have e2z : (HomologicalComplex.homologyMap (relConeMap (singularToSmoothCochainHom I M)
      (singularToSmoothCochainHom I A) (singular_restrict_square I A)) n).hom
      ((LinearEquiv.ofBijective _ (relCone_singular_bijective I A n)).symm
        ((LinearEquiv.ofBijective _ (relCone_deRham_bijective I A n)) x)) =
      (HomologicalComplex.homologyMap (relConeMap (deRhamCochainHom I M) (deRhamCochainHom I A)
        (deRham_restrict_square I A)) n).hom x :=
    (LinearEquiv.ofBijective _ (relCone_singular_bijective I A n)).apply_symm_apply _
  refine (congrArg (fun φ : ssetRelativeCochainComplex (pair (TopCat.of M) (A : Set M)) ⟶
    smoothCochainComplex I M => (HomologicalComplex.homologyMap φ n).hom
    (relDeRhamEquiv I A n x)) hchain).trans ?_
  refine (homologyMap_comp_apply' _ _ n _).trans ?_
  refine (homologyMap_comp_apply' _ _ n _).trans ?_
  refine (congrArg (fun v => (HomologicalComplex.homologyMap
    (relConeFst (smoothRestrictHom I M A)) n).hom ((HomologicalComplex.homologyMap
      (relConeMap (singularToSmoothCochainHom I M) (singularToSmoothCochainHom I A)
        (singular_restrict_square I A)) n).hom v)) e3y).trans ?_
  refine (congrArg (fun v => (HomologicalComplex.homologyMap
    (relConeFst (smoothRestrictHom I M A)) n).hom v) e2z).trans ?_
  refine (homologyMap_comp_apply' _ _ n _).symm.trans ?_
  refine (congrArg (fun φ : relCone (formRestrictHom I M A) ⟶ smoothCochainComplex I M =>
    (HomologicalComplex.homologyMap φ n).hom x) hchain2.symm).trans ?_
  refine (homologyMap_comp_apply' _ _ n _).trans ?_
  exact (LinearMap.congr_fun (deRhamHom_eq_homologyMap (I := I) (M := M) n) _).symm

end RelativeToAbsolute

end IndexTheory.DeRham

end

noncomputable section

open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff Topology

namespace IndexTheory.DeRham


section ConeCocycles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (A : Opens M)

theorem formRestrictHom_apply (m : ℕ) (w : DifferentialForm I M m) :
    ((formRestrictHom I M A).f m).hom w = restrictOpens I A m w := rfl

/-- A closed form vanishing on `A` gives the relative cocycle `(w, 0)`. -/
theorem relCone_mem_cocycles_of_vanish (m : ℕ) (w : DifferentialForm I M m)
    (hw : w ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) m)
    (hvan : ∀ x : M, x ∈ A → w x = 0) :
    ((w, 0) : relConeX (deRhamCochainComplex (IM := I) (M := M))
      (deRhamCochainComplex (IM := I) (M := A)) m) ∈
      cocomplexCycles (relCone (formRestrictHom I M A)) m := by
  have hres : restrictOpens I A m w = 0 := by
    apply ContMDiffSection.ext
    intro p
    rw [restrictOpens_apply]
    exact hvan p p.2
  change ((relCone (formRestrictHom I M A)).d m (m + 1)).hom (w, 0) = 0
  rw [relCone_d]
  change relConeD (formRestrictHom I M A) m (w, 0) = 0
  rw [relConeD_apply]
  refine Prod.ext ?_ ?_
  · exact hw
  · change toLow _ m (((formRestrictHom I M A).f m).hom w) - coneLowD _ m 0 = 0
    rw [formRestrictHom_apply, hres]
    exact show toLow (deRhamCochainComplex (IM := I) (M := A)) m 0 -
      coneLowD (deRhamCochainComplex (IM := I) (M := A)) m 0 = 0 by
        rw [map_zero, map_zero, sub_zero]

theorem relCone_cocycle_fst (m : ℕ) (p : relConeX (deRhamCochainComplex (IM := I) (M := M))
      (deRhamCochainComplex (IM := I) (M := A)) m)
    (hp : p ∈ cocomplexCycles (relCone (formRestrictHom I M A)) m) :
    p.1 ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) m := by
  have h : ((relCone (formRestrictHom I M A)).d m (m + 1)).hom p = 0 := hp
  rw [relCone_d] at h
  exact congrArg Prod.fst h

theorem relCone_cocycle_snd_zero (p : relConeX (deRhamCochainComplex (IM := I) (M := M))
      (deRhamCochainComplex (IM := I) (M := A)) 0)
    (hp : p ∈ cocomplexCycles (relCone (formRestrictHom I M A)) 0) :
    restrictOpens I A 0 p.1 = 0 := by
  have h : ((relCone (formRestrictHom I M A)).d 0 1).hom p = 0 := hp
  rw [relCone_d] at h
  have h2 := congrArg Prod.snd h
  change toLow _ 0 (((formRestrictHom I M A).f 0).hom p.1) - coneLowD _ 0 p.2 = 0 at h2
  have h3 : coneLowD (deRhamCochainComplex (IM := I) (M := A)) 0 p.2 = 0 := rfl
  rw [h3, sub_zero] at h2
  exact h2

theorem relCone_cocycle_snd_succ (k : ℕ) (p : relConeX (deRhamCochainComplex (IM := I) (M := M))
      (deRhamCochainComplex (IM := I) (M := A)) (k + 1))
    (hp : p ∈ cocomplexCycles (relCone (formRestrictHom I M A)) (k + 1)) :
    restrictOpens I A (k + 1) p.1 = exteriorDerivative (p.2 : DifferentialForm I A k) := by
  have h : ((relCone (formRestrictHom I M A)).d (k + 1) (k + 1 + 1)).hom p = 0 := hp
  rw [relCone_d] at h
  have h2 := congrArg Prod.snd h
  change toLow _ (k + 1) (((formRestrictHom I M A).f (k + 1)).hom p.1) -
    coneLowD _ (k + 1) p.2 = 0 at h2
  rw [sub_eq_zero] at h2
  have h3 : coneLowD (deRhamCochainComplex (IM := I) (M := A)) (k + 1) p.2 =
      exteriorDerivative (p.2 : DifferentialForm I A k) := by
    change ((deRhamCochainComplex (IM := I) (M := A)).d k (k + 1)).hom p.2 = _
    rw [deRhamCochainComplex_d]
    rfl
  rw [h3] at h2
  exact h2

end ConeCocycles

section CompactSupport

variable {n : ℕ} {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace (n + 1)) K]
  [IsManifold (𝓡∂ (n + 1)) ∞ K] [T2Space K] [CompactSpace K]

attribute [local instance] Topology.interiorOpensChartedSpace

local instance interiorOpens_isManifold' :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (Topology.interiorOpens (n := n) (M := K)) :=
  DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞

omit [T2Space K] [CompactSpace K] in
/-- **The collar part of the interior sees exactly the image of `H(K, ∂K) → H(K)`.** For a
defining function `r` of the boundary whose sublevel `{r < b}` is a collar (in the sense of the
two bijectivity hypotheses), the image of `H^m(int K, {r < b}) → H^m(int K)` is the pullback to
`int K` of the image of `H^m(K, ∂K) → H^m(K)`. -/
theorem range_relToAbs_collar (m : ℕ) (r : C(K, ℝ)) (hrn : ∀ x, 0 ≤ r x)
    (hrzero : ∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary K) {b : ℝ}
    (hmaps : MapsTo (𝟙 (TopCat.of K)) ((𝓡∂ (n + 1)).boundary K) {x | r x < b})
    (h1 : Function.Bijective (ssetRelativeCohomologyPullback (pairMap (𝟙 (TopCat.of K)) hmaps) m))
    (h2 : Function.Bijective (ssetRelativeCohomologyPullback
      (pairMap (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C({x | 0 < r x}, K)))
        (show MapsTo Subtype.val {x : {x | 0 < r x} | (x : K) ∈ {x | r x < b}}
          {x | r x < b} from fun _ hx => hx)) m)) :
    Set.range (ssetRelativeToAbsoluteCohomology
        (pair (TopCat.of (Topology.interiorOpens (n := n) (M := K)))
          {x : Topology.interiorOpens (n := n) (M := K) | r x < b}) m) =
      ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Topology.interiorOpens (n := n) (M := K), K)))) m ''
        Set.range (ssetRelativeToAbsoluteCohomology
          (pair (TopCat.of K) ((𝓡∂ (n + 1)).boundary K)) m) := by
  have hS : ((Topology.interiorOpens (n := n) (M := K) : Opens K) : Set K) = {x | 0 < r x} := by
    ext x
    change x ∉ (𝓡∂ (n + 1)).boundary K ↔ 0 < r x
    rw [← hrzero]
    exact ⟨fun hx => lt_of_le_of_ne (hrn x) (Ne.symm hx), fun hx => hx.ne'⟩
  let φ := Homeomorph.setCongr hS
  have himg : φ '' {x : (Topology.interiorOpens (n := n) (M := K)) | r x < b} =
      {x : {x | 0 < r x} | (x : K) ∈ {x | r x < b}} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨φ.symm x, hx, φ.apply_symm_apply x⟩
  let e := IndexTheory.pairIsoOfHomeomorph
    (X := TopCat.of (Topology.interiorOpens (n := n) (M := K)))
    (Y := TopCat.of {x | 0 < r x}) φ himg
  have he := bijective_ssetRelativeCohomologyPullback_of_iso e m
  have key : ∀ w, ssetRelativeToAbsoluteCohomology _ m (ssetRelativeCohomologyPullback e.hom m
      (ssetRelativeCohomologyPullback (pairMap (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C({x | 0 < r x}, K))) (show MapsTo Subtype.val {x : {x | 0 < r x} | (x : K) ∈ {x | r x < b}}
          {x | r x < b} from fun _ hx => hx)) m w)) =
      ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Topology.interiorOpens (n := n) (M := K), K)))) m
        (ssetRelativeToAbsoluteCohomology _ m
          (ssetRelativeCohomologyPullback (pairMap (𝟙 (TopCat.of K)) hmaps) m w)) := by
    intro w
    rw [ssetRelativeToAbsoluteCohomology_natural, ssetRelativeToAbsoluteCohomology_natural,
      ssetRelativeToAbsoluteCohomology_natural, ← ssetCohomologyPullback_comp]
    exact ssetCohomologyPullback_comp (TopCat.toSSet.map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Topology.interiorOpens (n := n) (M := K), K))))
      (pairMap (𝟙 (TopCat.of K)) hmaps).hom.right m _
  ext y'
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := he.2 y
    obtain ⟨w, rfl⟩ := h2.2 v
    exact ⟨_, ⟨_, rfl⟩, (key w).symm⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ := h1.2 z
    exact ⟨_, key w⟩

local instance interiorOpens_sigmaCompact' :
    SigmaCompactSpace (Topology.interiorOpens (n := n) (M := K)) :=
  sigmaCompactSpace_opens (𝓡∂ (n + 1)) _

variable (K) in
/-- The de Rham classes, on the interior `U = int K`, of closed forms with compact support. -/
def compactSupportClasses (m : ℕ) :
    Set (deRhamCohomology (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (M := Topology.interiorOpens (n := n) (M := K)) m) :=
  {c | ∃ (w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Topology.interiorOpens (n := n) (M := K)) m)
      (hw : w ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
        (M := Topology.interiorOpens (n := n) (M := K))) m),
      IsCompact (closure {x | w x ≠ 0}) ∧ cocomplexCycleClass _ m ⟨w, hw⟩ = c}

omit [T2Space K] in
theorem isCompact_interior_superlevel (r : C(K, ℝ))
    (hrzero : ∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary K) {c : ℝ} (hc : 0 < c) :
    IsCompact {x : Topology.interiorOpens (n := n) (M := K) | c ≤ r x} := by
  rw [Subtype.isCompact_iff]
  have himg : (Subtype.val '' {x : Topology.interiorOpens (n := n) (M := K) | c ≤ r x}) =
      {x : K | c ≤ r x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      change x ∉ (𝓡∂ (n + 1)).boundary K
      rw [← hrzero]
      exact (lt_of_lt_of_le hc hx).ne'
  rw [himg]
  exact (isClosed_le continuous_const r.continuous).isCompact

/-- **Compactly supported forms on the interior and relative cohomology.** For a compact
manifold with boundary `K` with interior `U`, the de Rham classes on `U` of closed forms with
compact support correspond, under the de Rham isomorphism `H_dR(U) ≅ H(U; ℝ)`, exactly to the
pullbacks to `U` of the image of `H^m(K, ∂K; ℝ) → H^m(K; ℝ)`. (Together with the bijectivity of
`H(K) → H(U)`, `bijective_ssetCohomologyPullback_interior`, this identifies
`image(H_c(U) → H(U))` with `image(H(K, ∂K) → H(K))`.) -/
theorem image_compactSupportClasses (m : ℕ) :
    deRhamSingularEquivSigmaCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (M := Topology.interiorOpens (n := n) (M := K)) m '' compactSupportClasses K m =
      ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Topology.interiorOpens (n := n) (M := K), K)))) m ''
        Set.range (ssetRelativeToAbsoluteCohomology
          (pair (TopCat.of K) ((𝓡∂ (n + 1)).boundary K)) m) := by
  obtain ⟨r, hrn, hrzero, a, ha, h⟩ :=
    exists_definingFunction_boundary_relativeCohomology (n := n) (M := K)
  have hmapsOf : ∀ b, 0 < b →
      MapsTo (𝟙 (TopCat.of K)) ((𝓡∂ (n + 1)).boundary K) {x | r x < b} := by
    intro b hb x hx
    change r x < b
    rw [(hrzero x).mpr hx]
    exact hb
  have hrc : Continuous fun x : Topology.interiorOpens (n := n) (M := K) => r x :=
    r.continuous.comp continuous_subtype_val
  let A : ℝ → Opens (Topology.interiorOpens (n := n) (M := K)) := fun b =>
    ⟨{x | r x < b}, isOpen_lt hrc continuous_const⟩
  have hRange : ∀ b, 0 < b → b ≤ a → Set.range (ssetRelativeToAbsoluteCohomology
      (pair (TopCat.of (Topology.interiorOpens (n := n) (M := K))) ((A b : Opens _) : Set _)) m) =
      ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Topology.interiorOpens (n := n) (M := K), K)))) m ''
        Set.range (ssetRelativeToAbsoluteCohomology
          (pair (TopCat.of K) ((𝓡∂ (n + 1)).boundary K)) m) := fun b hb hba =>
    range_relToAbs_collar m r hrn hrzero (hmapsOf b hb) (h b hb hba (hmapsOf b hb) m).1
      (h b hb hba (hmapsOf b hb) m).2
  have hpos : ∀ x : Topology.interiorOpens (n := n) (M := K), 0 < r x := by
    intro x
    have hx : (x : K) ∉ (𝓡∂ (n + 1)).boundary K := x.2
    rw [← hrzero] at hx
    exact lt_of_le_of_ne (hrn _) (Ne.symm hx)
  ext c'
  constructor
  · rintro ⟨c, ⟨w, hw, hcpt, rfl⟩, rfl⟩
    obtain ⟨b, hb, hba, hvan⟩ : ∃ b : ℝ, ∃ _ : 0 < b, ∃ _ : b ≤ a,
        ∀ x : Topology.interiorOpens (n := n) (M := K), r x < b → w x = 0 := by
      rcases (closure {x | w x ≠ 0}).eq_empty_or_nonempty with hC | hC
      · refine ⟨a, ha, le_rfl, fun x _ => ?_⟩
        by_contra hx
        have hxC : x ∈ closure {x | w x ≠ 0} := subset_closure hx
        rw [hC] at hxC
        exact hxC
      · obtain ⟨x0, hx0, hmin⟩ := hcpt.exists_isMinOn hC hrc.continuousOn
        refine ⟨min (r x0) a, lt_min (hpos x0) ha, min_le_right _ _, fun x hx => ?_⟩
        by_contra hwx
        have hxC : x ∈ closure {x | w x ≠ 0} := subset_closure hwx
        have h1 : r x0 ≤ r x := hmin hxC
        linarith [min_le_left (r x0) a]
    have hcyc := relCone_mem_cocycles_of_vanish 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A b) m w hw
      (fun x hx => hvan x hx)
    rw [← hRange b hb hba]
    refine ⟨relDeRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A b) m
      (cocomplexCycleClass _ m ⟨_, hcyc⟩), ?_⟩
    rw [relDeRhamEquiv_toAbsolute, homologyMap_cocomplexCycleClass]
    rfl
  · intro hc'
    rw [← hRange a ha le_rfl] at hc'
    obtain ⟨y, rfl⟩ := hc'
    obtain ⟨⟨p, hp⟩, hX⟩ := cocomplexCycleClass_surjective
      (relCone (formRestrictHom 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (Topology.interiorOpens (n := n) (M := K)) (A a))) m
      ((relDeRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a) m).symm y)
    have hw := relCone_cocycle_fst 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a) m p hp
    have hy : ssetRelativeToAbsoluteCohomology _ m y =
        deRhamSingularEquivSigmaCompact 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) m
          (cocomplexCycleClass _ m ⟨p.1, hw⟩) := by
      have h0 := relDeRhamEquiv_toAbsolute 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a) m
        ((relDeRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a) m).symm y)
      rw [LinearEquiv.apply_symm_apply, ← hX, homologyMap_cocomplexCycleClass] at h0
      exact h0
    rw [hy]
    refine ⟨_, ?_, rfl⟩
    cases m with
    | zero =>
      refine ⟨p.1, hw, ?_, rfl⟩
      have hres := relCone_cocycle_snd_zero 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a) p hp
      have hvan : ∀ x : Topology.interiorOpens (n := n) (M := K), r x < a →
          (show DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
            (Topology.interiorOpens (n := n) (M := K)) 0 from p.1) x = 0 := by
        intro x hx
        have h1 := congrArg (fun f : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a) 0 =>
          f ⟨x, hx⟩) hres
        exact (restrictOpens_apply _ (A a) (p.1 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
            (Topology.interiorOpens (n := n) (M := K)) 0) ⟨x, hx⟩).symm.trans h1
      refine (isCompact_interior_superlevel r hrzero ha).of_isClosed_subset isClosed_closure
        (closure_minimal (fun x hx => not_lt.mp fun h => hx (hvan x h))
          (isClosed_le continuous_const hrc))
    | succ k =>
      have hres := relCone_cocycle_snd_succ 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a) k p hp
      obtain ⟨χ, hχs, hχt, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (n := ⊤)
        (s := {x : Topology.interiorOpens (n := n) (M := K) | 3 * a / 4 ≤ r x})
        (t := {x : Topology.interiorOpens (n := n) (M := K) | r x ≤ a / 2})
        (isClosed_le continuous_const hrc) (isClosed_le hrc continuous_const) (by
          rw [Set.disjoint_left]
          intro x h1 h2
          have h1' : 3 * a / 4 ≤ r x := h1
          have h2' : r x ≤ a / 2 := h2
          linarith)
      have hχ : tsupport χ ⊆ ((A a : Opens _) : Set (Topology.interiorOpens (n := n) (M := K))) := by
        have hsub : tsupport χ ⊆ {x : Topology.interiorOpens (n := n) (M := K) | r x ≤ 3 * a / 4} := by
          apply closure_minimal _ (isClosed_le hrc continuous_const)
          intro x hx
          by_contra hle
          exact hx (hχs (show x ∈ {x : Topology.interiorOpens (n := n) (M := K) | 3 * a / 4 ≤ r x}
            from le_of_lt (not_le.mp (show ¬ (r x ≤ 3 * a / 4) from hle))))
        intro x hx
        have h1 : r x ≤ 3 * a / 4 := hsub hx
        change r x < a
        linarith
      let O : Opens (Topology.interiorOpens (n := n) (M := K)) :=
        ⟨{x | r x < a / 2}, isOpen_lt hrc continuous_const⟩
      have hOA : O ≤ A a := by
        intro x hx
        have h1 : r x < a / 2 := hx
        change r x < a
        linarith
      have hO : ∀ x ∈ O, χ x = 1 := fun x hx =>
        hχt (show x ∈ {x : Topology.interiorOpens (n := n) (M := K) | r x ≤ a / 2}
          from le_of_lt (show r x < a / 2 from hx))
      have hc : IsCompact ((O : Set (Topology.interiorOpens (n := n) (M := K)))ᶜ) := by
        have hOc : ((O : Set (Topology.interiorOpens (n := n) (M := K)))ᶜ) =
            {x : Topology.interiorOpens (n := n) (M := K) | a / 2 ≤ r x} := by
          ext x
          exact show ¬ (r x < a / 2) ↔ a / 2 ≤ r x from not_lt
        rw [hOc]
        exact isCompact_interior_superlevel r hrzero (half_pos ha)
      have hcpt := hasCompactSupport_sub_d_cutoffForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a)
        p.1 p.2 hres χ hχ O hOA hO hc
      let θ := cutoffForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (A a) p.2 χ hχ
      let w1 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (Topology.interiorOpens (n := n) (M := K)) (k + 1) := p.1
      have hdθ : exteriorDerivative θ =
          ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
            (M := Topology.interiorOpens (n := n) (M := K))).d k (k + 1)).hom θ := by
        rw [deRhamCochainComplex_d]
        rfl
      have hw' : (w1 - exteriorDerivative θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (Topology.interiorOpens (n := n) (M := K)) (k + 1)) ∈ cocomplexCycles
          (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
            (M := Topology.interiorOpens (n := n) (M := K))) (k + 1) := by
        show ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
          (M := Topology.interiorOpens (n := n) (M := K))).d (k + 1) (k + 1 + 1)).hom
            (w1 - exteriorDerivative θ) = 0
        rw [deRhamCochainComplex_d]
        change exteriorDerivativeLinearMap (k + 1) (w1 - exteriorDerivative θ) = 0
        rw [map_sub]
        change exteriorDerivative w1 - exteriorDerivative (exteriorDerivative θ) = 0
        rw [exteriorDerivative_sq, sub_zero]
        have hw0 := hw
        change ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
          (M := Topology.interiorOpens (n := n) (M := K))).d (k + 1) (k + 1 + 1)).hom p.1 = 0 at hw0
        rw [deRhamCochainComplex_d] at hw0
        exact hw0
      refine ⟨w1 - exteriorDerivative θ, hw', hcpt, ?_⟩
      rw [← sub_eq_zero, ← map_sub, cocomplexCycleClass_eq_zero_iff_succ]
      refine ⟨-θ, ?_⟩
      rw [deRhamCochainComplex_d]
      change exteriorDerivativeLinearMap k (-θ) = w1 - exteriorDerivative θ - w1
      rw [map_neg]
      change -exteriorDerivative θ = w1 - exteriorDerivative θ - w1
      abel

end CompactSupport

end IndexTheory.DeRham
