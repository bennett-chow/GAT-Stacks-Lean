import IndexTheory.DeRham.CompactSupportDeRham
import IndexTheory.DeRham.DeRhamMultiplicative

/-!
# Wedge and cup for relative de Rham classes

Smooth relative cochains of an open pair compute singular relative cohomology
(`singularToSmoothRelHom_bijective`), and the relative de Rham isomorphism carries the class of
`(w ∧ β, 0)`, for a closed form `w` vanishing on `A` and a closed form `β`, to the relative ⌣
absolute cup product of the classes of `(w, 0)` and `β` (`relDeRhamEquiv_wedge`).
-/

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section RelativeWedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {A : Set M}

/-- The cut-off pullback of a form vanishing on `A` along a simplex in `A` vanishes on `Δ^n`. -/
theorem pbCut_eqOn_zero_of_vanish {n p : ℕ} (α : DifferentialForm I M p)
    (hα : ∀ x ∈ A, α x = 0) (σ : SmoothSimplex I M n) (hσ : ∀ x, σ.1 x ∈ A) :
    Set.EqOn (pbCut α σ) 0 (stdSimplexAff n) := by
  intro x hx
  rw [pbCut_eqOn α σ hx]
  have h1 : σ.extension x = σ.1 ⟨x, hx⟩ := σ.extension_apply ⟨x, hx⟩
  have h2 : α (σ.extension x) = 0 := by
    rw [h1]
    exact hα _ (hσ _)
  change (α (σ.extension x)).compContinuousLinearMap _ = 0
  rw [h2]
  rfl

/-- **The integral of a form vanishing on `A` is a relative cochain.** -/
theorem deRhamCochainMap_mem_relCochains {p : ℕ} (α : DifferentialForm I M p)
    (hα : ∀ x ∈ A, α x = 0) : deRhamCochainMap p α ∈ relCochains I A p := by
  intro σ hσ
  rw [deRhamCochainMap_apply, integralSimplex_eq_pbCut,
    integralStd_congr (pbCut_eqOn_zero_of_vanish α hα σ hσ)]
  unfold integralStd
  simp

/-- **The wedge homotopy cochain of a form vanishing on `A` is relative.** -/
theorem homotopyCochain_mem_relCochains (N p q : ℕ) (h : p + q = N + 1)
    (α : DifferentialForm I M p) (hα : ∀ x ∈ A, α x = 0) (β : DifferentialForm I M q) :
    homotopyCochain N p q h α β ∈ relCochains I A N := by
  intro σ hσ
  change hfam N p q h (pbCut α σ) (pbCut β σ) = 0
  rw [(hfam_spec N).1.congr p q h (pbCut α σ) 0 (pbCut β σ) (pbCut β σ)
    (pbCut_eqOn_zero_of_vanish α hα σ hσ) (fun _ _ => rfl)]
  exact (hfam_spec N).1.zero_left h (contDiff_pbCut β σ)

omit [IsManifold I ∞ M] in
/-- **The cup product of a relative cochain with any cochain is relative.** -/
theorem cupTo_mem_relCochains (N : ℕ) {p q : ℕ} (hN : p + q = N) {f : SmoothCochain I M p}
    (hf : f ∈ relCochains I A p) (g : SmoothCochain I M q) :
    cupTo N hN f g ∈ relCochains I A N := by
  intro σ hσ
  rw [cupTo_apply, hf _ (fun x => by rw [SmoothSimplex.sub_apply]; exact hσ _), zero_mul]

end RelativeWedge

end IndexTheory.DeRham

end
noncomputable section

open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

section SmoothRelativeComparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] (A : Opens M)

variable (M) in
/-- The inclusion of relative smooth cochains into smooth cochains. -/
def relCochainInclusion : relCochainComplex I M (A : Set M) ⟶ smoothCochainComplex I M where
  f k := ModuleCat.ofHom (relCochains I (A : Set M) k).subtype
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [relCochainComplex_d, smoothCochainComplex_d]
    rfl

theorem relCochainInclusion_comp_smoothRestrictHom :
    relCochainInclusion I M A ≫ smoothRestrictHom I M A = 0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  funext τ
  exact f.2 (τ.pushforward Subtype.val contMDiff_subtype_val) (fun x => (τ.1 x).2)

theorem pushforward_val_injective (k : ℕ) :
    Function.Injective (fun τ : SmoothSimplex I A k =>
      τ.pushforward Subtype.val contMDiff_subtype_val) := by
  intro τ₁ τ₂ h
  apply SmoothSimplex.ext
  intro x
  exact Subtype.ext (congrArg (fun s : SmoothSimplex I M k => s.1 x) h)

theorem smoothRestrictHom_surjective (k : ℕ) :
    Function.Surjective ((smoothRestrictHom I M A).f k).hom := by
  intro g
  classical
  refine ⟨Function.extend (fun τ : SmoothSimplex I A k =>
    τ.pushforward Subtype.val contMDiff_subtype_val) g 0, ?_⟩
  funext τ
  exact (pushforward_val_injective I A k).extend_apply g 0 τ

theorem smoothRestrict_exact (k : ℕ) (f : SmoothCochain I M k)
    (hf : ((smoothRestrictHom I M A).f k).hom f = 0) :
    ∃ u, ((relCochainInclusion I M A).f k).hom u = f := by
  refine ⟨(⟨f, fun σ hσ => ?_⟩ : relCochains I (A : Set M) k), rfl⟩
  have h1 := congrFun hf (σ.restrict A hσ)
  rw [← SmoothSimplex.restrict_pushforward_val σ A hσ]
  exact h1

theorem relCone_smooth_kernel_bijective (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (kerToRelCone (relCochainInclusion I M A) (smoothRestrictHom I M A)
        (relCochainInclusion_comp_smoothRestrictHom I A)) n).hom :=
  kerToRelCone_bijective _ (fun _ => Subtype.val_injective) (smoothRestrictHom_surjective I A)
    (fun k f hf => smoothRestrict_exact I A k f hf) n

theorem singularToSmoothCochain_mem_relCochains (k : ℕ)
    (f : ssetRelativeCochains (pair (TopCat.of M) (A : Set M)) k) :
    singularToSmoothCochain I M k f.1 ∈ relCochains I (A : Set M) k := by
  intro σ hσ
  have hmem : σ.toSingularSimplex ∈ (singSub (TopCat.of M) (A : Set M)).obj (Opposite.op ⦋k⦌) := by
    rw [mem_singSub_iff]
    rintro _ ⟨y, rfl⟩
    rw [SmoothSimplex.toSSetObjEquiv_toSingularSimplex, SmoothSimplex.toContinuousSimplex_apply]
    exact hσ _
  obtain ⟨τ, hτ⟩ := hmem
  change f.1 σ.toSingularSimplex = 0
  rw [← hτ]
  exact congrFun f.2 τ

variable (M) in
/-- Restriction of relative singular cochains to smooth simplices. -/
def singularToSmoothRelHom :
    ssetRelativeCochainComplex (pair (TopCat.of M) (A : Set M)) ⟶
      relCochainComplex I M (A : Set M) where
  f k := ModuleCat.ofHom (LinearMap.codRestrict (relCochains I (A : Set M) k)
    ((singularToSmoothCochain I M k).comp
      (ssetRelativeCochains (pair (TopCat.of M) (A : Set M)) k).subtype)
    (fun f => singularToSmoothCochain_mem_relCochains I A k f))
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [ssetRelativeCochainComplex_d, relCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact smoothCoboundary_singularToSmoothCochain i f.1

theorem kerToRelCone_singular_comp :
    kerToRelCone (ssetRelativeCochainInclusion (pair (TopCat.of M) (A : Set M)))
        (singularRestrictHom M A) (relativeInclusion_comp_singularRestrictHom A) ≫
      relConeMap (singularToSmoothCochainHom I M) (singularToSmoothCochainHom I A)
        (singular_restrict_square I A) =
      singularToSmoothRelHom I M A ≫ kerToRelCone (relCochainInclusion I M A)
        (smoothRestrictHom I M A) (relCochainInclusion_comp_smoothRestrictHom I A) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  refine Prod.ext rfl ?_
  change coneLowMapX (singularToSmoothCochainHom I A) k 0 = 0
  exact map_zero _

end SmoothRelativeComparison


section SmoothRelativeBijective

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] (A : Opens M)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem homologyMap_kerToRelCone_singularToSmoothRelHom (n : ℕ)
    (y : ssetRelativeCohomology (pair (TopCat.of M) (A : Set M)) n) :
    (HomologicalComplex.homologyMap (kerToRelCone (relCochainInclusion I M A)
        (smoothRestrictHom I M A) (relCochainInclusion_comp_smoothRestrictHom I A)) n).hom
      ((HomologicalComplex.homologyMap (singularToSmoothRelHom I M A) n).hom y) =
    (HomologicalComplex.homologyMap (relConeMap (singularToSmoothCochainHom I M)
        (singularToSmoothCochainHom I A) (singular_restrict_square I A)) n).hom
      ((HomologicalComplex.homologyMap (kerToRelCone
        (ssetRelativeCochainInclusion (pair (TopCat.of M) (A : Set M)))
        (singularRestrictHom M A) (relativeInclusion_comp_singularRestrictHom A)) n).hom y) := by
  have h1 := homologyMap_comp_apply' (singularToSmoothRelHom I M A) (kerToRelCone
    (relCochainInclusion I M A) (smoothRestrictHom I M A)
    (relCochainInclusion_comp_smoothRestrictHom I A)) n y
  have h2 := homologyMap_comp_apply' (kerToRelCone
    (ssetRelativeCochainInclusion (pair (TopCat.of M) (A : Set M)))
    (singularRestrictHom M A) (relativeInclusion_comp_singularRestrictHom A))
    (relConeMap (singularToSmoothCochainHom I M) (singularToSmoothCochainHom I A)
      (singular_restrict_square I A)) n y
  exact h1.symm.trans ((congrArg (fun φ : ssetRelativeCochainComplex (pair (TopCat.of M) (A : Set M)) ⟶
    relCone (smoothRestrictHom I M A) => (HomologicalComplex.homologyMap φ n).hom y)
    (kerToRelCone_singular_comp I A).symm).trans h2)

/-- **Singular and smooth relative cohomology agree** for an open pair of a σ-compact
boundaryless manifold. -/
theorem singularToSmoothRelHom_bijective (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (singularToSmoothRelHom I M A) n).hom := by
  have hA : SigmaCompactSpace A := sigmaCompactSpace_opens I A
  refine ((relCone_smooth_kernel_bijective I A n).of_comp_iff' _).mp ?_
  have h : ⇑(HomologicalComplex.homologyMap (kerToRelCone (relCochainInclusion I M A)
        (smoothRestrictHom I M A) (relCochainInclusion_comp_smoothRestrictHom I A)) n).hom ∘
      ⇑(HomologicalComplex.homologyMap (singularToSmoothRelHom I M A) n).hom =
      ⇑(HomologicalComplex.homologyMap (relConeMap (singularToSmoothCochainHom I M)
        (singularToSmoothCochainHom I A) (singular_restrict_square I A)) n).hom ∘
      ⇑(HomologicalComplex.homologyMap (kerToRelCone
        (ssetRelativeCochainInclusion (pair (TopCat.of M) (A : Set M)))
        (singularRestrictHom M A) (relativeInclusion_comp_singularRestrictHom A)) n).hom :=
    funext (homologyMap_kerToRelCone_singularToSmoothRelHom I A n)
  rw [h]
  exact (relCone_singular_bijective I A n).comp (relCone_kernel_bijective A n)

/-- On a form vanishing on `A`, the relative de Rham isomorphism followed by restriction to
smooth simplices is the class of the (relative) integration cochain. -/
theorem singularToSmoothRelHom_relDeRhamEquiv (m : ℕ) (w : DifferentialForm I M m)
    (hw : w ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) m)
    (hvan : ∀ x : M, x ∈ A → w x = 0)
    (hrel : (⟨deRhamCochainMap m w, deRhamCochainMap_mem_relCochains w hvan⟩ :
      relCochains I (A : Set M) m) ∈ cocomplexCycles (relCochainComplex I M (A : Set M)) m) :
    (HomologicalComplex.homologyMap (singularToSmoothRelHom I M A) m).hom
      (relDeRhamEquiv I A m (cocomplexCycleClass _ m
        ⟨_, relCone_mem_cocycles_of_vanish I A m w hw hvan⟩)) =
      cocomplexCycleClass _ m ⟨_, hrel⟩ := by
  apply (relCone_smooth_kernel_bijective I A m).1
  refine (homologyMap_kerToRelCone_singularToSmoothRelHom I A m _).trans ?_
  have e3y := (LinearEquiv.ofBijective _ (relCone_kernel_bijective A m)).apply_symm_apply
    ((LinearEquiv.ofBijective _ (relCone_singular_bijective I A m)).symm
      ((LinearEquiv.ofBijective _ (relCone_deRham_bijective I A m))
        (cocomplexCycleClass _ m ⟨_, relCone_mem_cocycles_of_vanish I A m w hw hvan⟩)))
  refine (congrArg (fun v => (HomologicalComplex.homologyMap (relConeMap
    (singularToSmoothCochainHom I M) (singularToSmoothCochainHom I A)
    (singular_restrict_square I A)) m).hom v) e3y).trans ?_
  refine ((LinearEquiv.ofBijective _ (relCone_singular_bijective I A m)).apply_symm_apply _).trans ?_
  change (HomologicalComplex.homologyMap (relConeMap (deRhamCochainHom I M) (deRhamCochainHom I A)
    (deRham_restrict_square I A)) m).hom (cocomplexCycleClass _ m _) = _
  rw [homologyMap_cocomplexCycleClass, homologyMap_cocomplexCycleClass]
  congr 1
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change coneLowMapX (deRhamCochainHom I A) m 0 = 0
  exact map_zero _

end SmoothRelativeBijective


section RelativeWedgeCup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] (A : Opens M)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem mem_cocycles_deRham_iff {k : ℕ} (w : DifferentialForm I M k) :
    w ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) k ↔
      exteriorDerivative w = 0 := by
  change ((deRhamCochainComplex (IM := I) (M := M)).d k (k + 1)).hom w = 0 ↔ _
  rw [deRhamCochainComplex_d]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem wedge_vanish_of_vanish {k l : ℕ} (w : DifferentialForm I M k) (β : DifferentialForm I M l)
    (hvan : ∀ x : M, x ∈ A → w x = 0) :
    ∀ x : M, x ∈ A → (DifferentialForm.wedge w β) x = 0 := by
  have hr : restrictOpens I A k w = 0 := by
    apply ContMDiffSection.ext
    intro p
    rw [restrictOpens_apply]
    exact hvan p p.2
  have hW : restrictOpens I A (k + l) (DifferentialForm.wedge w β) = 0 := by
    change pullback (Subtype.val : A → M) contMDiff_subtype_val (DifferentialForm.wedge w β) = 0
    rw [pullback_wedge]
    change DifferentialForm.wedge (restrictOpens I A k w) (restrictOpens I A l β) = 0
    rw [hr, wedge_zero_left_form]
  intro x hx
  have h1 := congrArg (fun f : DifferentialForm I A (k + l) => f ⟨x, hx⟩) hW
  exact (restrictOpens_apply I A (DifferentialForm.wedge w β) ⟨x, hx⟩).symm.trans h1

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem deRhamCochainMap_mem_relCocycles {k : ℕ} (w : DifferentialForm I M k)
    (hw : exteriorDerivative w = 0) (hvan : ∀ x : M, x ∈ A → w x = 0) :
    (⟨deRhamCochainMap k w, deRhamCochainMap_mem_relCochains w hvan⟩ :
      relCochains I (A : Set M) k) ∈ cocomplexCycles (relCochainComplex I M (A : Set M)) k := by
  change ((relCochainComplex I M (A : Set M)).d k (k + 1)).hom
    ⟨deRhamCochainMap k w, deRhamCochainMap_mem_relCochains w hvan⟩ = 0
  rw [relCochainComplex_d]
  apply Subtype.ext
  change smoothCoboundary k (deRhamCochainMap k w) = 0
  rw [← deRhamCochainMap_exteriorDerivative, hw, map_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- A relative difference that is a relative coboundary gives equal relative classes. -/
theorem relCocycleClass_eq_of_sub {k : ℕ} (a b : relCochains I (A : Set M) (k + 1))
    (ha : a ∈ cocomplexCycles (relCochainComplex I M (A : Set M)) (k + 1))
    (hb : b ∈ cocomplexCycles (relCochainComplex I M (A : Set M)) (k + 1))
    (T : SmoothCochain I M k) (hT : T ∈ relCochains I (A : Set M) k)
    (h : (a : SmoothCochain I M (k + 1)) - b = smoothCoboundary k T) :
    cocomplexCycleClass (relCochainComplex I M (A : Set M)) (k + 1) ⟨a, ha⟩ =
      cocomplexCycleClass (relCochainComplex I M (A : Set M)) (k + 1) ⟨b, hb⟩ := by
  rw [← sub_eq_zero, ← map_sub]
  refine (relCocycleClass_eq_zero_iff_succ (A : Set M) k _).mpr ⟨⟨T, hT⟩, ?_⟩
  apply Subtype.ext
  exact h.symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem exists_rel_primitive {k : ℕ} (a b : relCochains I (A : Set M) (k + 1))
    (ha : a ∈ cocomplexCycles (relCochainComplex I M (A : Set M)) (k + 1))
    (hb : b ∈ cocomplexCycles (relCochainComplex I M (A : Set M)) (k + 1))
    (h : cocomplexCycleClass (relCochainComplex I M (A : Set M)) (k + 1) ⟨a, ha⟩ =
      cocomplexCycleClass (relCochainComplex I M (A : Set M)) (k + 1) ⟨b, hb⟩) :
    ∃ T : SmoothCochain I M k, ∃ _ : T ∈ relCochains I (A : Set M) k,
      (a : SmoothCochain I M (k + 1)) - b = smoothCoboundary k T := by
  rw [← sub_eq_zero, ← map_sub] at h
  obtain ⟨T, hT⟩ := (relCocycleClass_eq_zero_iff_succ (A : Set M) k _).mp h
  refine ⟨T.1, T.2, ?_⟩
  have := congrArg (fun z : relCochains I (A : Set M) (k + 1) =>
    (z : SmoothCochain I M (k + 1))) hT
  exact this.symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem exists_smooth_primitive {k : ℕ} (a b : SmoothCochain I M (k + 1))
    (ha : a ∈ cocomplexCycles (smoothCochainComplex I M) (k + 1))
    (hb : b ∈ cocomplexCycles (smoothCochainComplex I M) (k + 1))
    (h : cocomplexCycleClass (smoothCochainComplex I M) (k + 1) ⟨a, ha⟩ =
      cocomplexCycleClass (smoothCochainComplex I M) (k + 1) ⟨b, hb⟩) :
    ∃ T : SmoothCochain I M k, a - b = smoothCoboundary k T := by
  rw [← sub_eq_zero, ← map_sub, cocomplexCycleClass_eq_zero_iff_succ,
    smoothCochainComplex_d] at h
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.symm⟩

theorem cocomplexCycleClass_eq_ssetCocycleClass {X : SSet.{0}} {k : ℕ} (g : SSetCochain X k)
    (hg : g ∈ cocomplexCycles (ssetCochainComplex X) k) :
    cocomplexCycleClass _ k ⟨g, hg⟩ = ssetCocycleClass k ⟨g, by
      have h : ((ssetCochainComplex X).d k (k + 1)).hom g = 0 := hg
      rw [ssetCochainComplex_d] at h
      exact h⟩ := by
  apply (ModuleCat.mono_iff_injective ((ssetCochainComplex X).homologyι k)).mp inferInstance
  rw [cocomplexCycleClass_homologyι, ssetCocycleClass_homologyι]


omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The cochain algebra behind the relative cup compatibility. -/
theorem cup_relative_algebra {p q : ℕ} (W : SmoothCochain I M (p + 1 + q + 1))
    (Sa Iw : SmoothCochain I M (p + 1)) (Sg Iβ : SmoothCochain I M (q + 1))
    (u : SmoothCochain I M p) (v : SmoothCochain I M q) (H : SmoothCochain I M (p + 1 + q))
    (hSa : Sa - Iw = smoothCoboundary p u) (hSg : Sg - Iβ = smoothCoboundary q v)
    (hδSg : smoothCoboundary (q + 1) Sg = 0) (hδIw : smoothCoboundary (p + 1) Iw = 0)
    (e : W - cupTo (p + 1 + q + 1) (by omega) Iw Iβ = smoothCoboundary (p + 1 + q) H) :
    W - cupTo (p + 1 + q + 1) (by omega) Sa Sg = smoothCoboundary (p + 1 + q)
      (H - cupTo (p + 1 + q) (show p + (q + 1) = p + 1 + q by omega) u Sg -
        (-1 : ℝ) ^ (p + 1) • cupTo (p + 1 + q) (show (p + 1) + q = p + 1 + q from rfl) Iw v) := by
  have L1 := smoothCoboundary_cupTo p (q + 1) (p + 1 + q) (by omega) u Sg
  have L2 := smoothCoboundary_cupTo (p + 1) q (p + 1 + q) rfl Iw v
  rw [hδSg, map_zero, smul_zero, add_zero] at L1
  rw [hδIw, LinearMap.map_zero₂, zero_add] at L2
  rw [map_sub, map_sub, map_smul, L1, L2, smul_smul]
  have hsq : ((-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ (p + 1)) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hsq, one_smul]
  have hSa'' : Sa = Iw + smoothCoboundary p u := by rw [← hSa]; abel
  have hIβ : Iβ = Sg - smoothCoboundary q v := by rw [← hSg]; abel
  rw [hIβ] at e
  rw [← e, hSa'']
  simp only [map_add, map_sub, LinearMap.add_apply]
  abel


omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The smooth relative core of the cup compatibility. -/
theorem relClass_wedge_eq_cup {p q : ℕ} (w : DifferentialForm I M (p + 1))
    (hw0 : exteriorDerivative w = 0) (hvan : ∀ x : M, x ∈ A → w x = 0)
    (β : DifferentialForm I M (q + 1)) (hβ0 : exteriorDerivative β = 0)
    (a : ssetRelativeCochains (pair (TopCat.of M) (A : Set M)) (p + 1))
    (g : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) (q + 1))
    (hg' : g ∈ (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) (q + 1)).ker)
    (u : SmoothCochain I M p) (hu : u ∈ relCochains I (A : Set M) p)
    (hSa : singularToSmoothCochain I M (p + 1) a.1 - deRhamCochainMap (p + 1) w =
      smoothCoboundary p u)
    (v : SmoothCochain I M q)
    (hSg : singularToSmoothCochain I M (q + 1) g - deRhamCochainMap (q + 1) β =
      smoothCoboundary q v)
    (hW : (⟨deRhamCochainMap ((p + 1) + (q + 1)) (DifferentialForm.wedge w β),
      deRhamCochainMap_mem_relCochains _ (wedge_vanish_of_vanish I A w β hvan)⟩ :
        relCochains I (A : Set M) ((p + 1) + (q + 1))) ∈
      cocomplexCycles (relCochainComplex I M (A : Set M)) ((p + 1) + (q + 1)))
    (hb : (⟨singularToSmoothCochain I M ((p + 1) + (q + 1))
        (ssetCupTo ((p + 1) + (q + 1)) rfl a.1 g),
      singularToSmoothCochain_mem_relCochains I A _
        (ssetRelativeCupTo (pair (TopCat.of M) (A : Set M)) (p + 1) (q + 1) _ rfl a g)⟩ :
        relCochains I (A : Set M) ((p + 1) + (q + 1))) ∈
      cocomplexCycles (relCochainComplex I M (A : Set M)) ((p + 1) + (q + 1))) :
    cocomplexCycleClass (relCochainComplex I M (A : Set M)) ((p + 1) + (q + 1)) ⟨_, hW⟩ =
      cocomplexCycleClass (relCochainComplex I M (A : Set M)) ((p + 1) + (q + 1)) ⟨_, hb⟩ := by
  have hδSg : smoothCoboundary (q + 1) (singularToSmoothCochain I M (q + 1) g) = 0 := by
    have h1 := smoothCoboundary_singularToSmoothCochain (I := I) (M := M) (q + 1) g
    have hg0 : ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) (q + 1) g = 0 := hg'
    rw [hg0, map_zero] at h1
    exact h1
  have hδIw : smoothCoboundary (p + 1) (deRhamCochainMap (p + 1) w) = 0 := by
    rw [← deRhamCochainMap_exteriorDerivative, hw0, map_zero]
  have e := deRhamCochainMap_wedgeForm_sub_cupTo_succ (N := p + 1 + q)
    (rfl : (p + 1) + (q + 1) = (p + 1 + q) + 1) w β
  rw [hw0, hβ0, homotopyCochain_zero_left, homotopyCochain_zero_right, smul_zero, add_zero,
    add_zero] at e
  have hwf : wedgeForm (n := p + 1 + q + 1) (p := p + 1) (q := q + 1) rfl w β =
      DifferentialForm.wedge w β :=
    ContMDiffSection.ext fun _ => by
      ext v
      rfl
  rw [hwf] at e
  have hcupS : singularToSmoothCochain I M ((p + 1) + (q + 1))
      (ssetCupTo ((p + 1) + (q + 1)) rfl a.1 g) =
      cupTo ((p + 1) + (q + 1)) rfl (singularToSmoothCochain I M (p + 1) a.1)
        (singularToSmoothCochain I M (q + 1) g) :=
    (cupTo_singularToSmoothCochain (p + 1) (q + 1) _ rfl _ g).symm
  have hT1 := homotopyCochain_mem_relCochains (A := (A : Set M)) (p + 1 + q) (p + 1) (q + 1) rfl
    w hvan β
  have hT2 := cupTo_mem_relCochains (A := (A : Set M)) (p + 1 + q) (show p + (q + 1) = p + 1 + q
    by omega) hu (singularToSmoothCochain I M (q + 1) g)
  have hT3 := cupTo_mem_relCochains (A := (A : Set M)) (p + 1 + q) (show (p + 1) + q = p + 1 + q
    from rfl) (deRhamCochainMap_mem_relCochains w hvan) v
  refine relCocycleClass_eq_of_sub I A _ _ _ _
    (homotopyCochain (p + 1 + q) (p + 1) (q + 1) rfl w β -
      cupTo (p + 1 + q) (show p + (q + 1) = p + 1 + q by omega) u
        (singularToSmoothCochain I M (q + 1) g) -
      (-1 : ℝ) ^ (p + 1) • cupTo (p + 1 + q) (show (p + 1) + q = p + 1 + q from rfl)
        (deRhamCochainMap (p + 1) w) v)
    (Submodule.sub_mem _ (Submodule.sub_mem _ hT1 hT2) (Submodule.smul_mem _ _ hT3)) ?_
  change deRhamCochainMap ((p + 1) + (q + 1)) (DifferentialForm.wedge w β) -
    singularToSmoothCochain I M ((p + 1) + (q + 1)) (ssetCupTo ((p + 1) + (q + 1)) rfl a.1 g) = _
  rw [hcupS]
  exact cup_relative_algebra I _ _ _ _ _ _ _ _ hSa hSg hδSg hδIw e

/-- **C1: wedge ↔ cup, relative against absolute.** For a closed `(p+1)`-form `w` vanishing on
`A` and a closed `(q+1)`-form `β`, the relative de Rham class of `(w ∧ β, 0)` corresponds to the
relative ⌣ absolute cup product of the classes of `(w, 0)` and `β` in singular cohomology. -/
theorem relDeRhamEquiv_wedge {p q : ℕ} (w : DifferentialForm I M (p + 1))
    (hw : w ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) (p + 1))
    (hvan : ∀ x : M, x ∈ A → w x = 0) (β : DifferentialForm I M (q + 1))
    (hβ : β ∈ cocomplexCycles (deRhamCochainComplex (IM := I) (M := M)) (q + 1)) :
    relDeRhamEquiv I A ((p + 1) + (q + 1)) (cocomplexCycleClass _ _ ⟨_,
      relCone_mem_cocycles_of_vanish I A _ (DifferentialForm.wedge w β)
        ((mem_cocycles_deRham_iff I _).mpr (exteriorDerivative_wedge_eq_zero
          ((mem_cocycles_deRham_iff I w).mp hw) ((mem_cocycles_deRham_iff I β).mp hβ)))
        (wedge_vanish_of_vanish I A w β hvan)⟩) =
      ssetRelativeCohomologyCup (pair (TopCat.of M) (A : Set M)) (p + 1) (q + 1)
        ((p + 1) + (q + 1)) rfl
        (relDeRhamEquiv I A (p + 1) (cocomplexCycleClass _ _
          ⟨_, relCone_mem_cocycles_of_vanish I A _ w hw hvan⟩))
        (deRhamSingularEquivSigmaCompact I (q + 1)
          (cocomplexCycleClass _ (q + 1) ⟨β, hβ⟩)) := by
  have hw0 := (mem_cocycles_deRham_iff I w).mp hw
  have hβ0 := (mem_cocycles_deRham_iff I β).mp hβ
  have hW0 := exteriorDerivative_wedge_eq_zero hw0 hβ0
  apply (singularToSmoothRelHom_bijective I A _).1
  rw [singularToSmoothRelHom_relDeRhamEquiv I A _ (DifferentialForm.wedge w β)
    ((mem_cocycles_deRham_iff I _).mpr hW0) (wedge_vanish_of_vanish I A w β hvan)
    (deRhamCochainMap_mem_relCocycles I A _ hW0 (wedge_vanish_of_vanish I A w β hvan))]
  obtain ⟨⟨a, ha⟩, hxa⟩ := cocomplexCycleClass_surjective
    (ssetRelativeCochainComplex (pair (TopCat.of M) (A : Set M))) (p + 1)
    (relDeRhamEquiv I A (p + 1) (cocomplexCycleClass _ _
      ⟨_, relCone_mem_cocycles_of_vanish I A _ w hw hvan⟩))
  obtain ⟨⟨g, hg⟩, hyg⟩ := cocomplexCycleClass_surjective
    (ssetCochainComplex (TopCat.toSSet.obj (TopCat.of M))) (q + 1)
    (deRhamSingularEquivSigmaCompact I (q + 1) (cocomplexCycleClass _ (q + 1) ⟨β, hβ⟩))
  -- F1: the restriction of `a` is cohomologous to `∫ w` relatively
  have hF1 := singularToSmoothRelHom_relDeRhamEquiv I A (p + 1) w hw hvan
    (deRhamCochainMap_mem_relCocycles I A w hw0 hvan)
  rw [← hxa, homologyMap_cocomplexCycleClass] at hF1
  obtain ⟨u, hu, hSa⟩ := exists_rel_primitive I A _ _ _ _ hF1
  -- F2: the restriction of `g` is cohomologous to `∫ β`
  have hF2 := singularToSmoothCohomology_deRhamSingularEquivSigmaCompact I (q + 1)
    (cocomplexCycleClass _ (q + 1) ⟨β, hβ⟩)
  rw [← hyg] at hF2
  have hF2' := (homologyMap_singularToSmoothCochainHom I (q + 1) _).trans hF2
  rw [homologyMap_cocomplexCycleClass, deRhamHom_eq_homologyMap] at hF2'
  have hF2'' := hF2'.trans (homologyMap_cocomplexCycleClass (deRhamCochainHom I M) (q + 1) ⟨β, hβ⟩)
  obtain ⟨v, hSg⟩ := exists_smooth_primitive I _ _ _ _ hF2''
  have ha' : a ∈ (ssetRelativeCoboundary (pair (TopCat.of M) (A : Set M)) (p + 1)).ker := by
    have h := ha
    change ((ssetRelativeCochainComplex (pair (TopCat.of M) (A : Set M))).d (p + 1)
      (p + 1 + 1)).hom a = 0 at h
    rw [ssetRelativeCochainComplex_d] at h
    exact h
  have hg' : g ∈ (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) (q + 1)).ker := by
    have h := hg
    change ((ssetCochainComplex (TopCat.toSSet.obj (TopCat.of M))).d (q + 1)
      (q + 1 + 1)).hom g = 0 at h
    rw [ssetCochainComplex_d] at h
    exact h
  rw [← hxa, ← hyg, cocomplexCycleClass_eq_ssetCocycleClass g hg]
  have hcup := ssetRelativeCohomologyCup_class (pair (TopCat.of M) (A : Set M)) (p + 1) (q + 1)
    ((p + 1) + (q + 1)) rfl ⟨a, ha'⟩ ⟨g, hg'⟩
  refine Eq.trans ?_ (congrArg (fun z => (HomologicalComplex.homologyMap
    (singularToSmoothRelHom I M A) ((p + 1) + (q + 1))).hom z) hcup).symm
  let c := ssetRelativeCocycleCup (pair (TopCat.of M) (A : Set M)) (p + 1) (q + 1)
    ((p + 1) + (q + 1)) rfl ⟨a, ha'⟩ ⟨g, hg'⟩
  have hc : (c : ssetRelativeCochains (pair (TopCat.of M) (A : Set M)) ((p + 1) + (q + 1))) ∈
      cocomplexCycles (ssetRelativeCochainComplex (pair (TopCat.of M) (A : Set M)))
        ((p + 1) + (q + 1)) := by
    change ((ssetRelativeCochainComplex (pair (TopCat.of M) (A : Set M))).d _ _).hom _ = 0
    rw [ssetRelativeCochainComplex_d]
    exact c.2
  refine Eq.trans ?_ (homologyMap_cocomplexCycleClass (singularToSmoothRelHom I M A)
    ((p + 1) + (q + 1)) ⟨_, hc⟩).symm
  exact relClass_wedge_eq_cup I A w hw0 hvan β hβ0
    (show ssetRelativeCochains (pair (TopCat.of M) (A : Set M)) (p + 1) from a) g hg' u hu hSa v hSg
    _ _

end RelativeWedgeCup

end IndexTheory.DeRham
