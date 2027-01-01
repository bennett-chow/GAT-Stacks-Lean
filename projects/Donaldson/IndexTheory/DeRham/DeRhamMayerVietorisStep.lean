import IndexTheory.DeRham.SmoothMayerVietoris
import IndexTheory.DeRham.DeRhamTheoremSkeleton
import IndexTheory.DeRham.DeRhamMayerVietorisNatural
import IndexTheory.DeRham.DeRhamDisjointUnion
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-! # The Mayer–Vietoris step of the de Rham theorem

Integration over smooth simplices is a morphism of cochain complexes `deRhamCochainHom`, and the
de Rham homomorphism is the induced map in cohomology (`deRhamHom_eq_homologyMap`). For two open
sets `U, V` of `M`, integration gives a morphism `mvIntegrationShort` from the de Rham
Mayer–Vietoris short exact sequence `0 → Ω(M) → Ω(U) × Ω(V) → Ω(U ⊓ V) → 0` to the smooth
singular one `0 → C_{U,V}(M) → C(U) × C(V) → C(U ⊓ V) → 0` (cochains on `{U, V}`-small
simplices); the squares commute because integration commutes with restriction
(`integralSimplex_pullback`). The five lemma for the long exact cohomology sequences
(`isIso_homologyMap_τ₁_of_shortExact`, via Mathlib's `ComposableArrows` five lemma, and the
three-lemma in degree `0`), together with the decomposition of the middle terms
(`bijective_homologyMap_mvIntegrationMiddle`) and the quasi-isomorphism `C(M) → C_{U,V}(M)` when
`U ⊔ V = ⊤`, gives `isDeRhamIso_of_sup_eq_top`; applied to the open submanifold `U ⊔ V` with the
cover by the copies of `U` and `V`, this proves the Mayer–Vietoris step `mayerVietorisStep`
(hypothesis (H2) of `DeRhamTheoremSkeleton`) for σ-compact Hausdorff manifolds modelled on a
finite-dimensional space.

Universes: the manifolds live in `Type (max u w)` where the model space `E` lives in `Type u`, so
that de Rham and smooth singular cochain complexes live in the same category.
-/

noncomputable section

open Set Function TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w t

private theorem homologyMap_apply_eq' {K L : CochainComplex (ModuleCat.{t} ℝ) ℕ} (φ : K ⟶ L)
    (k : ℕ) {x : K.homology k} {y : L.homology k} {z : K.X k}
    (hx : K.homologyι k x = K.pOpcycles k z) (hy : L.homologyι k y = L.pOpcycles k (φ.f k z)) :
    HomologicalComplex.homologyMap φ k x = y := by
  apply (ModuleCat.mono_iff_injective (L.homologyι k)).mp inferInstance
  rw [hy]
  have h1 := congrArg (fun g => g x) (HomologicalComplex.homologyι_naturality (φ := φ) (i := k))
  have h2 := congrArg (fun g => g z) (HomologicalComplex.p_opcyclesMap (φ := φ) (i := k))
  exact h1.trans ((congrArg (HomologicalComplex.opcyclesMap φ k) hx).trans h2)

section Integration

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type (max u w)} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

variable (I M) in
/-- Integration over smooth simplices as a map of cochain complexes. -/
def deRhamCochainHom : deRhamCochainComplex (IM := I) (M := M) ⟶ smoothCochainComplex I M where
  f k := ModuleCat.ofHom (deRhamCochainMap k)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [deRhamCochainComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact (deRhamCochainMap_exteriorDerivative i α).symm

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem smoothCocycleClass_homologyι'' (k : ℕ)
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

/-- The de Rham homomorphism is the map induced in cohomology by integration. -/
theorem deRhamHom_eq_homologyMap (k : ℕ) :
    deRhamHom (I := I) (M := M) k =
      (HomologicalComplex.homologyMap (deRhamCochainHom I M) k).hom := by
  apply LinearMap.ext
  intro c
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := M) k c
  have h := deRhamToSmoothCohomology_closedFormToDeRham deRhamCochainMap
    deRhamCochainMap_exteriorDerivative k α
  refine h.trans ?_
  exact (homologyMap_apply_eq' (deRhamCochainHom I M) k (djClosedFormToDeRham_homologyι k α)
    (smoothCocycleClass_homologyι'' k _)).symm

end Integration

/-! ### Integration as a morphism of Mayer–Vietoris short exact sequences -/

section MayerVietoris

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type (max u w)} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] (U V : Opens M)

variable (I) in
/-- Integration on the middle Mayer–Vietoris complexes `Ω(U) × Ω(V) → C(U) × C(V)`. -/
def mvIntegrationMiddle : mvMiddleComplex I U V ⟶ smvMiddleComplex I U V where
  f n := ModuleCat.ofHom ((deRhamCochainMap (I := I) (M := U) n).prodMap
    (deRhamCochainMap (I := I) (M := V) n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [mvMiddleComplex_d, smvMiddleComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (deRhamCochainMap_exteriorDerivative i x.1).symm
      (deRhamCochainMap_exteriorDerivative i x.2).symm

variable (I) in
/-- Integration as a morphism from the de Rham Mayer–Vietoris short exact sequence to the
smooth singular one (with `{U, V}`-small cochains on `M`). -/
def mvIntegrationShort : mvShortComplex I U V ⟶ smvShortComplex (I := I) U V where
  τ₁ := deRhamCochainHom I M ≫ smallRestrictHom (I := I) (M := M) (smvFamily U V)
  τ₂ := mvIntegrationMiddle I U V
  τ₃ := deRhamCochainHom I (U ⊓ V : Opens M)
  comm₁₂ := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    refine Prod.ext (funext fun τ => ?_) (funext fun τ => ?_)
    · exact (integralSimplex_pullback η contMDiff_subtype_val τ).symm
    · exact (integralSimplex_pullback η contMDiff_subtype_val τ).symm
  comm₂₃ := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext ρ
    change integralSimplex x.1 (ρ.toLarger inf_le_left) -
        integralSimplex x.2 (ρ.toLarger inf_le_right) =
      deRhamCochainMap n (restrictIncl I (inf_le_left : U ⊓ V ≤ U) n x.1 -
        restrictIncl I (inf_le_right : U ⊓ V ≤ V) n x.2) ρ
    rw [map_sub, Pi.sub_apply]
    exact congrArg₂ (· - ·) (integralSimplex_pullback x.1 (contMDiff_inclusion _) ρ).symm
      (integralSimplex_pullback x.2 (contMDiff_inclusion _) ρ).symm

theorem mvIntegrationShort_τ₁ :
    (mvIntegrationShort I U V).τ₁ =
      deRhamCochainHom I M ≫ smallRestrictHom (I := I) (M := M) (smvFamily U V) :=
  rfl

theorem mvIntegrationShort_τ₂ : (mvIntegrationShort I U V).τ₂ = mvIntegrationMiddle I U V :=
  rfl

theorem mvIntegrationShort_τ₃ :
    (mvIntegrationShort I U V).τ₃ = deRhamCochainHom I (U ⊓ V : Opens M) :=
  rfl

theorem mvIntegrationMiddle_smvFst :
    mvIntegrationMiddle I U V ≫ smvFst I U V = mvFst I U V ≫ deRhamCochainHom I U := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem mvIntegrationMiddle_smvSnd :
    mvIntegrationMiddle I U V ≫ smvSnd I U V = mvSnd I U V ≫ deRhamCochainHom I V := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem mvInl_mvIntegrationMiddle :
    mvInl I U V ≫ mvIntegrationMiddle I U V = deRhamCochainHom I U ≫ smvInl I U V := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext rfl (map_zero (deRhamCochainMap (I := I) (M := V) n))

theorem mvInr_mvIntegrationMiddle :
    mvInr I U V ≫ mvIntegrationMiddle I U V = deRhamCochainHom I V ≫ smvInr I U V := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext (map_zero (deRhamCochainMap (I := I) (M := U) n)) rfl

/-- If integration is bijective in cohomology on `U` and on `V`, it is bijective on the
cohomology of the middle Mayer–Vietoris complexes. -/
theorem bijective_homologyMap_mvIntegrationMiddle (n : ℕ)
    (hU : Function.Bijective (HomologicalComplex.homologyMap (deRhamCochainHom I U) n).hom)
    (hV : Function.Bijective (HomologicalComplex.homologyMap (deRhamCochainHom I V) n).hom) :
    Function.Bijective (HomologicalComplex.homologyMap (mvIntegrationMiddle I U V) n).hom := by
  have eF : ∀ z, (HomologicalComplex.homologyMap (smvFst I U V) n).hom
      ((HomologicalComplex.homologyMap (mvIntegrationMiddle I U V) n).hom z) =
      (HomologicalComplex.homologyMap (deRhamCochainHom I U) n).hom
        ((HomologicalComplex.homologyMap (mvFst I U V) n).hom z) := fun z => by
    have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
      (mvIntegrationMiddle_smvFst (I := I) U V)
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact congrArg (fun f => f.hom z) h
  have eS : ∀ z, (HomologicalComplex.homologyMap (smvSnd I U V) n).hom
      ((HomologicalComplex.homologyMap (mvIntegrationMiddle I U V) n).hom z) =
      (HomologicalComplex.homologyMap (deRhamCochainHom I V) n).hom
        ((HomologicalComplex.homologyMap (mvSnd I U V) n).hom z) := fun z => by
    have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
      (mvIntegrationMiddle_smvSnd (I := I) U V)
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact congrArg (fun f => f.hom z) h
  have eL : ∀ a, (HomologicalComplex.homologyMap (mvIntegrationMiddle I U V) n).hom
      ((HomologicalComplex.homologyMap (mvInl I U V) n).hom a) =
      (HomologicalComplex.homologyMap (smvInl I U V) n).hom
        ((HomologicalComplex.homologyMap (deRhamCochainHom I U) n).hom a) := fun a => by
    have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
      (mvInl_mvIntegrationMiddle (I := I) U V)
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact congrArg (fun f => f.hom a) h
  have eR : ∀ b, (HomologicalComplex.homologyMap (mvIntegrationMiddle I U V) n).hom
      ((HomologicalComplex.homologyMap (mvInr I U V) n).hom b) =
      (HomologicalComplex.homologyMap (smvInr I U V) n).hom
        ((HomologicalComplex.homologyMap (deRhamCochainHom I V) n).hom b) := fun b => by
    have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
      (mvInr_mvIntegrationMiddle (I := I) U V)
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact congrArg (fun f => f.hom b) h
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 : (HomologicalComplex.homologyMap (mvFst I U V) n).hom z = 0 := by
      apply hU.1
      rw [← eF, hz, map_zero, map_zero]
    have h2 : (HomologicalComplex.homologyMap (mvSnd I U V) n).hom z = 0 := by
      apply hV.1
      rw [← eS, hz, map_zero, map_zero]
    rw [← homologyMap_mvFst_mvInl_add I U V n z, h1, h2, map_zero, map_zero, add_zero]
  · intro w
    obtain ⟨a, ha⟩ := hU.2 ((HomologicalComplex.homologyMap (smvFst I U V) n).hom w)
    obtain ⟨b, hb⟩ := hV.2 ((HomologicalComplex.homologyMap (smvSnd I U V) n).hom w)
    refine ⟨(HomologicalComplex.homologyMap (mvInl I U V) n).hom a +
      (HomologicalComplex.homologyMap (mvInr I U V) n).hom b, ?_⟩
    rw [map_add, eL, eR, ha, hb, homologyMap_smvFst_smvInl_add]

end MayerVietoris

/-! ### The five lemma for a morphism of short exact sequences of cochain complexes -/

section FiveLemma

variable {C : Type*} [Category C] [Abelian C]

/-- For a morphism `φ` of short exact sequences of `ℕ`-indexed cochain complexes, if `φ.τ₂` and
`φ.τ₃` induce isomorphisms in cohomology in every degree, then so does `φ.τ₁`. -/
theorem isIso_homologyMap_τ₁_of_shortExact {S₁ S₂ : ShortComplex (CochainComplex C ℕ)}
    (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h₂ : ∀ n, IsIso (HomologicalComplex.homologyMap φ.τ₂ n))
    (h₃ : ∀ n, IsIso (HomologicalComplex.homologyMap φ.τ₃ n)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap φ.τ₁ n) := by
  cases n with
  | zero =>
    have m₁ : Mono (HomologicalComplex.homologyMap S₁.f 0) := by
      have := hS₁.mono_f
      exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 (fun i => by simp)
    have m₂ : Mono (HomologicalComplex.homologyMap S₂.f 0) := by
      have := hS₂.mono_f
      exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 (fun i => by simp)
    have := h₂ 0
    have := h₃ 0
    exact Abelian.isIso_of_isIso_of_mono
      (HomologicalComplex.HomologySequence.mapComposableArrows₂ φ 0)
      (HomologicalComplex.HomologySequence.composableArrows₂_exact hS₁ 0)
      (HomologicalComplex.HomologySequence.composableArrows₂_exact hS₂ 0) m₁ m₂
      (h₂ 0) (show Mono (HomologicalComplex.homologyMap φ.τ₃ 0) from inferInstance)
  | succ n =>
    have := h₂ n
    have := h₃ (n + 1)
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono' (k := 1) (by omega)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ n (n + 1) rfl)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ n (n + 1) rfl)
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ n (n + 1) rfl)
      1 2 3 4 5 rfl rfl rfl rfl rfl
      (show Epi (HomologicalComplex.homologyMap φ.τ₂ n) from inferInstance) (h₃ n) (h₂ (n + 1))
      (show Mono (HomologicalComplex.homologyMap φ.τ₃ (n + 1)) from inferInstance)

end FiveLemma

/-! ### The Mayer–Vietoris step -/

section Step

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type (max u w)} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

theorem isIso_homologyMap_deRhamCochainHom (h : IsDeRhamIso I M) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (deRhamCochainHom I M) n) := by
  have hb := h n
  rw [deRhamHom_eq_homologyMap] at hb
  have : Mono (HomologicalComplex.homologyMap (deRhamCochainHom I M) n) :=
    (ModuleCat.mono_iff_injective _).mpr hb.1
  have : Epi (HomologicalComplex.homologyMap (deRhamCochainHom I M) n) :=
    (ModuleCat.epi_iff_surjective _).mpr hb.2
  exact isIso_of_mono_of_epi _

theorem isDeRhamIso_of_isIso_homologyMap
    (h : ∀ n, IsIso (HomologicalComplex.homologyMap (deRhamCochainHom I M) n)) :
    IsDeRhamIso I M := by
  intro n
  rw [deRhamHom_eq_homologyMap]
  have := h n
  exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
    (ModuleCat.epi_iff_surjective _).mp inferInstance⟩

theorem isIso_homologyMap_mvIntegrationMiddle (U V : Opens M) (hU : IsDeRhamIso I U)
    (hV : IsDeRhamIso I V) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (mvIntegrationMiddle I U V) n) := by
  have hb := bijective_homologyMap_mvIntegrationMiddle (I := I) U V n
    (by rw [← deRhamHom_eq_homologyMap]; exact hU n)
    (by rw [← deRhamHom_eq_homologyMap]; exact hV n)
  have : Mono (HomologicalComplex.homologyMap (mvIntegrationMiddle I U V) n) :=
    (ModuleCat.mono_iff_injective _).mpr hb.1
  have : Epi (HomologicalComplex.homologyMap (mvIntegrationMiddle I U V) n) :=
    (ModuleCat.epi_iff_surjective _).mpr hb.2
  exact isIso_of_mono_of_epi _

theorem isIso_homologyMap_mvIntegrationShort_τ₁ [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (U V : Opens M) (hUV : U ⊔ V = ⊤) (hU : IsDeRhamIso I U)
    (hV : IsDeRhamIso I V) (hUV' : IsDeRhamIso I (U ⊓ V : Opens M)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (mvIntegrationShort I U V).τ₁ n) :=
  isIso_homologyMap_τ₁_of_shortExact (mvIntegrationShort I U V)
    (mvShortComplex_shortExact I U V hUV) (smvShortComplex_shortExact (I := I) U V)
    (by rw [mvIntegrationShort_τ₂]; exact isIso_homologyMap_mvIntegrationMiddle U V hU hV)
    (by rw [mvIntegrationShort_τ₃]; exact isIso_homologyMap_deRhamCochainHom hUV') n

/-- **Mayer–Vietoris step for a cover.** If `U ⊔ V = ⊤` and `U`, `V`, `U ⊓ V` are de Rham, then
so is `M`. -/
theorem isDeRhamIso_of_sup_eq_top [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (U V : Opens M) (hUV : U ⊔ V = ⊤) (hU : IsDeRhamIso I U) (hV : IsDeRhamIso I V)
    (hUV' : IsDeRhamIso I (U ⊓ V : Opens M)) : IsDeRhamIso I M := by
  refine isDeRhamIso_of_isIso_homologyMap fun n => ?_
  have : IsIso (HomologicalComplex.homologyMap
      (smallRestrictHom (I := I) (M := M) (smvFamily U V)) n) :=
    isIso_homologyMap_smallRestrictHom (smvFamily_isOpen U V) (smvFamily_cover U V hUV) n
  have : IsIso (HomologicalComplex.homologyMap (deRhamCochainHom I M) n ≫
      HomologicalComplex.homologyMap (smallRestrictHom (I := I) (M := M) (smvFamily U V)) n) := by
    rw [← HomologicalComplex.homologyMap_comp, ← mvIntegrationShort_τ₁]
    exact isIso_homologyMap_mvIntegrationShort_τ₁ U V hUV hU hV hUV' n
  exact IsIso.of_isIso_comp_right _
    (HomologicalComplex.homologyMap (smallRestrictHom (I := I) (M := M) (smvFamily U V)) n)

end Step

section StepOpens

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type (max u w)} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

variable (I) in
/-- An open subset `Z ≤ W` of `N` is diffeomorphic to its copy `Z'` inside the open
submanifold `W`. -/
def opensInDiffeomorph {W Z : Opens N} {Z' : Opens W} (hZW : Z ≤ W)
    (hZ : ∀ p : W, p ∈ Z' ↔ (p : N) ∈ Z) : Z ≃ₘ⟮I, I⟯ Z' where
  toFun := opensInInv hZW hZ
  invFun := opensInMap hZ
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_opensInInv I hZW hZ
  contMDiff_invFun := contMDiff_opensInMap I hZ

variable [BoundarylessManifold I N]

/-- **(H2) The Mayer–Vietoris step** for open subsets of a σ-compact Hausdorff manifold modelled
on a finite-dimensional space: if `U`, `V` and `U ⊓ V` are de Rham, so is `U ⊔ V`. -/
theorem mayerVietorisStep [FiniteDimensional ℝ E] [T2Space N] [SigmaCompactSpace N] :
    MayerVietorisStep I N := by
  intro U V hU hV hUV
  have : SigmaCompactSpace (U ⊔ V : Opens N) := sigmaCompactSpace_opens I (U ⊔ V)
  refine isDeRhamIso_of_sup_eq_top (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V)
    (opensIn_sup_eq_top U V) ?_ ?_ ?_
  · exact hU.of_diffeomorph (opensInDiffeomorph I (le_sup_left : U ≤ U ⊔ V) fun _ => Iff.rfl)
  · exact hV.of_diffeomorph (opensInDiffeomorph I (le_sup_right : V ≤ U ⊔ V) fun _ => Iff.rfl)
  · exact hUV.of_diffeomorph (opensInDiffeomorph I (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)
      (mem_opensIn_inf_iff U V))

end StepOpens

end IndexTheory.DeRham
