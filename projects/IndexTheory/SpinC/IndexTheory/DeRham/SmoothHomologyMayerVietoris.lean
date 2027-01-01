import IndexTheory.DeRham.SmoothSmallChainComplex

/-! # Mayer–Vietoris for smooth singular homology

The canonical chain maps for two open sets form a short exact sequence with the
small-chain complex. Its homology sequence is the smooth Mayer–Vietoris sequence.
-/

noncomputable section
open Manifold TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Inclusion through a larger open set agrees with direct inclusion on smooth chains. -/
theorem smoothChainMap_val_inclusion {A B : Opens M} (h : A ≤ B) (k : ℕ)
    (c : SmoothChain I A k) :
    smoothChainMap (Subtype.val : B → M) contMDiff_subtype_val k
        (smoothChainMap (Opens.inclusion h) (contMDiff_inclusion h) k c) =
      smoothChainMap (Subtype.val : A → M) contMDiff_subtype_val k c := by
  rw [smoothChainMap_comp]
  rfl

private theorem chainsIn_left_le_smallChains (U V : Opens M) (k : ℕ) :
    chainsIn I (U : Set M) k ≤ smallChains I (smvFamily U V) k := by
  intro c hc
  rw [chainsIn, Finsupp.mem_supported] at hc
  rw [smallChains, Finsupp.mem_supported]
  intro σ hσ
  exact ⟨true, hc hσ⟩

private theorem chainsIn_right_le_smallChains (U V : Opens M) (k : ℕ) :
    chainsIn I (V : Set M) k ≤ smallChains I (smvFamily U V) k := by
  intro c hc
  rw [chainsIn, Finsupp.mem_supported] at hc
  rw [smallChains, Finsupp.mem_supported]
  intro σ hσ
  exact ⟨false, hc hσ⟩

variable (U V : Opens M)

/-- The first chain map in Mayer–Vietoris, `c ↦ (i_* c, -j_* c)`. -/
def smoothMVChainDifference (k : ℕ) :
    SmoothChain I (U ⊓ V : Opens M) k →ₗ[ℝ] SmoothChain I U k × SmoothChain I V k :=
  (smoothChainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
    (contMDiff_inclusion inf_le_left) k).prod
    (-(smoothChainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion inf_le_right) k))

/-- The second chain map in Mayer–Vietoris adds the ambient images. -/
def smoothMVChainSum (k : ℕ) :
    SmoothChain I U k × SmoothChain I V k →ₗ[ℝ] smallChains I (smvFamily U V) k :=
  ((smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k).coprod
    (smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k)).codRestrict _ (fun x =>
      Submodule.add_mem _
        (chainsIn_left_le_smallChains U V k (smoothChainMap_val_mem_chainsIn x.1))
        (chainsIn_right_le_smallChains U V k (smoothChainMap_val_mem_chainsIn x.2)))

theorem smoothMVChainDifference_apply (k : ℕ) (c : SmoothChain I (U ⊓ V : Opens M) k) :
    smoothMVChainDifference (I := I) U V k c =
      (smoothChainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion inf_le_left) k c,
       -smoothChainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion inf_le_right) k c) := rfl

theorem smoothMVChainSum_apply (k : ℕ) (x : SmoothChain I U k × SmoothChain I V k) :
    (smoothMVChainSum U V k x : SmoothChain I M k) =
      smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k x.1 +
        smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k x.2 := rfl

theorem smoothMVChainSum_difference (k : ℕ) (c : SmoothChain I (U ⊓ V : Opens M) k) :
    smoothMVChainSum U V k (smoothMVChainDifference U V k c) = 0 := by
  apply Subtype.ext
  rw [smoothMVChainSum_apply, smoothMVChainDifference_apply]
  dsimp only
  rw [map_neg, smoothChainMap_val_inclusion, smoothChainMap_val_inclusion, add_neg_cancel]
  rfl

theorem smoothMVChainDifference_injective (k : ℕ) :
    Function.Injective (smoothMVChainDifference (I := I) U V k) := by
  intro a b hab
  apply smoothChainMap_val_injective (U ⊓ V) k
  have h := congrArg (fun x => smoothChainMap (Subtype.val : U → M)
    contMDiff_subtype_val k x.1) hab
  simpa only [smoothMVChainDifference_apply, smoothChainMap_val_inclusion] using h

theorem smoothMVChainSum_surjective (k : ℕ) :
    Function.Surjective (smoothMVChainSum (I := I) U V k) := by
  intro s
  obtain ⟨a, ha, b, hb, hab⟩ := exists_split_smallChains s.2
  obtain ⟨a', ha'⟩ := exists_smoothChainMap_val_eq ha
  obtain ⟨b', hb'⟩ := exists_smoothChainMap_val_eq hb
  refine ⟨(a', b'), Subtype.ext ?_⟩
  rw [smoothMVChainSum_apply, ha', hb']
  exact hab.symm

theorem smoothMVChain_exact (k : ℕ) :
    Function.Exact (smoothMVChainDifference (I := I) U V k) (smoothMVChainSum U V k) := by
  intro x
  constructor
  · intro hx
    have hsum : smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k x.1 +
        smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k x.2 = 0 :=
      congrArg Subtype.val hx
    have hcU := smoothChainMap_val_mem_chainsIn x.1
    have hcV : smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k x.1 ∈
        chainsIn I (V : Set M) k := by
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact Submodule.neg_mem _ (smoothChainMap_val_mem_chainsIn x.2)
    have hc : smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k x.1 ∈
        chainsIn I ((U ⊓ V : Opens M) : Set M) k := by
      rw [chainsIn, Finsupp.mem_supported] at hcU hcV ⊢
      intro σ hσ y
      exact ⟨hcU hσ y, hcV hσ y⟩
    obtain ⟨c, hc⟩ := exists_smoothChainMap_val_eq hc
    refine ⟨c, Prod.ext ?_ ?_⟩
    · apply smoothChainMap_val_injective U k
      change smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k
        (smoothChainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion inf_le_left) k c) = _
      rw [smoothChainMap_val_inclusion, hc]
    · apply smoothChainMap_val_injective V k
      change smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k
        (-smoothChainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion inf_le_right) k c) = _
      rw [map_neg, smoothChainMap_val_inclusion, hc]
      rw [eq_neg_of_add_eq_zero_left hsum, neg_neg]
  · rintro ⟨c, rfl⟩
    exact smoothMVChainSum_difference U V k c

variable (I) in
/-- The product of the smooth chain complexes of the two open sets. -/
def smoothMVMiddleComplex : ChainComplex (ModuleCat ℝ) ℕ :=
  ChainComplex.of
    (fun k => ModuleCat.of ℝ (SmoothChain I U k × SmoothChain I V k))
    (fun k => ModuleCat.ofHom ((smoothBoundary k).prodMap (smoothBoundary k)))
    (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact Prod.ext (smoothBoundary_smoothBoundary k c.1)
        (smoothBoundary_smoothBoundary k c.2))

theorem smoothMVMiddleComplex_d (k : ℕ) :
    (smoothMVMiddleComplex I U V).d (k + 1) k =
      ModuleCat.ofHom ((smoothBoundary k).prodMap (smoothBoundary k)) :=
  ChainComplex.of_d
    (X := fun k => ModuleCat.of ℝ (SmoothChain I U k × SmoothChain I V k))
    (d := fun k => ModuleCat.ofHom ((smoothBoundary k).prodMap (smoothBoundary k))) k

/-- Inclusion with opposite signs as a chain-complex morphism. -/
def smoothMVDifferenceHom :
    smoothChainComplex I (U ⊓ V : Opens M) ⟶ smoothMVMiddleComplex I U V where
  f k := ModuleCat.ofHom (smoothMVChainDifference U V k)
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothChainComplex_d, smoothMVMiddleComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change SmoothChain I (U ⊓ V : Opens M) (j + 1) at c
    refine Prod.ext ?_ ?_
    · change smoothBoundary j
          (smoothChainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
            (contMDiff_inclusion inf_le_left) (j + 1) c) =
        smoothChainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion inf_le_left) j (smoothBoundary j c)
      exact smoothBoundary_smoothChainMap _ _ j c
    · change smoothBoundary j
          (-smoothChainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
            (contMDiff_inclusion inf_le_right) (j + 1) c) =
        -smoothChainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion inf_le_right) j (smoothBoundary j c)
      rw [map_neg, smoothBoundary_smoothChainMap]

/-- Addition of the two ambient images as a map to the small-chain complex. -/
def smoothMVSumHom : smoothMVMiddleComplex I U V ⟶
    smoothSmallChainComplex I M (smvFamily U V) where
  f k := ModuleCat.ofHom (smoothMVChainSum U V k)
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothSmallChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change smoothBoundary j (smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val (j + 1) c.1 +
        smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val (j + 1) c.2) =
      smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val j (smoothBoundary j c.1) +
        smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val j (smoothBoundary j c.2)
    rw [map_add, smoothBoundary_smoothChainMap, smoothBoundary_smoothChainMap]

theorem smoothMVDifferenceHom_comp_sum :
    smoothMVDifferenceHom (I := I) U V ≫ smoothMVSumHom U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact smoothMVChainSum_difference U V k

/-- The smooth Mayer–Vietoris short complex, with its canonical inclusion maps. -/
def smoothMVShortComplex : ShortComplex (ChainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (smoothMVDifferenceHom (I := I) U V) (smoothMVSumHom U V)
    (smoothMVDifferenceHom_comp_sum U V)

/-- The two-open smooth Mayer–Vietoris sequence is degreewise short exact. -/
theorem smoothMVShortComplex_shortExact :
    (smoothMVShortComplex (I := I) U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (smoothMVChain_exact U V k x).mp hx
  · exact (ModuleCat.mono_iff_injective _).mpr (smoothMVChainDifference_injective U V k)
  · exact (ModuleCat.epi_iff_surjective _).mpr (smoothMVChainSum_surjective U V k)

variable (I) in
/-- Inclusion of small chains identifies their homology with smooth singular homology. -/
def smoothMVHomologyIso (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (smoothSmallChainComplex I M (smvFamily U V)).homology k ≅
      smoothSingularHomology I M k :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap
    (smoothSmallChainInclusion I M (smvFamily U V)) k)
    ((ConcreteCategory.isIso_iff_bijective _).mpr
      (smoothSmallChainInclusion_homologyMap_bijective (smvFamily U V)
        (smvFamily_isOpen U V) (smvFamily_cover U V hUV) k))

/-- Addition of the ambient inclusions on the product chain complex. -/
def smoothMVSumTotal : smoothMVMiddleComplex I U V ⟶ smoothChainComplex I M :=
  smoothMVSumHom U V ≫ smoothSmallChainInclusion I M (smvFamily U V)

/-- The actual connecting map of the canonical small-chain short exact sequence. -/
def smoothMVSmallConnecting (k : ℕ) :
    (smoothSmallChainComplex I M (smvFamily U V)).homology (k + 1) ⟶
      smoothSingularHomology I (U ⊓ V : Opens M) k :=
  (smoothMVShortComplex_shortExact (I := I) U V).δ (k + 1) k (by simp)

variable (I) in
/-- The smooth homology Mayer–Vietoris connecting map. -/
def smoothMVConnecting (hUV : U ⊔ V = ⊤) (k : ℕ) :
    smoothSingularHomology I M (k + 1) ⟶
      smoothSingularHomology I (U ⊓ V : Opens M) k :=
  (smoothMVHomologyIso I U V hUV (k + 1)).inv ≫
    smoothMVSmallConnecting U V k

/-- The connecting map on a class represented by a small cycle is the actual boundary map
of the canonical short exact sequence. -/
theorem small_inclusion_smoothMVConnecting (hUV : U ⊔ V = ⊤) (k : ℕ) :
    HomologicalComplex.homologyMap (smoothSmallChainInclusion I M (smvFamily U V)) (k + 1) ≫
      smoothMVConnecting I U V hUV k =
        smoothMVSmallConnecting U V k := by
  change (smoothMVHomologyIso I U V hUV (k + 1)).hom ≫
    ((smoothMVHomologyIso I U V hUV (k + 1)).inv ≫ _) = _
  exact Iso.hom_inv_id_assoc _ _

/-- Mayer–Vietoris exactness at the middle homology object. -/
theorem smoothMV_exact_middle (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (HomologicalComplex.homologyMap (smoothMVDifferenceHom (I := I) U V) k)
      (HomologicalComplex.homologyMap (smoothMVSumTotal U V) k) := by
  have h := (smoothMVShortComplex_shortExact (I := I) U V).homology_exact₂ k
  have hker := h.moduleCat_range_eq_ker
  have heq : HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) k =
      HomologicalComplex.homologyMap (smoothMVSumHom U V) k ≫
        (smoothMVHomologyIso I U V hUV k).hom :=
    HomologicalComplex.homologyMap_comp ..
  intro x
  rw [heq]
  change (smoothMVHomologyIso I U V hUV k).hom
      (HomologicalComplex.homologyMap (smoothMVSumHom U V) k x) = 0 ↔ _
  have hinj := (ModuleCat.mono_iff_injective _).mp (inferInstance :
    Mono (smoothMVHomologyIso I U V hUV k).hom)
  have hz : (smoothMVHomologyIso I U V hUV k).hom
      (HomologicalComplex.homologyMap (smoothMVSumHom U V) k x) = 0 ↔
      HomologicalComplex.homologyMap (smoothMVSumHom U V) k x = 0 := by
    constructor
    · intro hx
      exact hinj (hx.trans (map_zero _).symm)
    · intro hx
      rw [hx, map_zero]
  exact hz.trans (SetLike.ext_iff.mp hker x).symm

/-- Mayer–Vietoris exactness at the homology of the whole manifold. -/
theorem smoothMV_exact_total (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) (k + 1))
      (smoothMVConnecting I U V hUV k) := by
  let e := smoothMVHomologyIso I U V hUV (k + 1)
  let δ := smoothMVSmallConnecting (I := I) U V k
  have hker : LinearMap.range
      (HomologicalComplex.homologyMap (smoothMVSumHom (I := I) U V) (k + 1)).hom =
      LinearMap.ker δ.hom := ((smoothMVShortComplex_shortExact (I := I) U V).homology_exact₃
        (k + 1) k (by simp)).moduleCat_range_eq_ker
  have heq : HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) (k + 1) =
      HomologicalComplex.homologyMap (smoothMVSumHom U V) (k + 1) ≫ e.hom :=
    HomologicalComplex.homologyMap_comp ..
  intro x
  change smoothSingularHomology I M (k + 1) at x
  constructor
  · intro hx
    have hsmall : e.inv x ∈ LinearMap.range
        (HomologicalComplex.homologyMap (smoothMVSumHom U V) (k + 1)).hom := by
      rw [hker]
      exact hx
    obtain ⟨y, hy⟩ := hsmall
    refine ⟨y, ?_⟩
    rw [heq]
    change e.hom (HomologicalComplex.homologyMap (smoothMVSumHom U V) (k + 1) y) = x
    rw [hy]
    exact congrArg (fun f => f x) e.inv_hom_id
  · rintro ⟨y, rfl⟩
    have hsmall : HomologicalComplex.homologyMap (smoothMVSumHom U V) (k + 1) y ∈
        LinearMap.ker δ.hom := by
      rw [← hker]
      exact LinearMap.mem_range_self _ y
    rw [heq]
    change δ (e.inv (e.hom (HomologicalComplex.homologyMap
      (smoothMVSumHom U V) (k + 1) y))) = 0
    have hid := congrArg (fun f => f (HomologicalComplex.homologyMap
      (smoothMVSumHom U V) (k + 1) y)) e.hom_inv_id
    exact (congrArg δ hid).trans hsmall

/-- Mayer–Vietoris exactness at the homology of the intersection. -/
theorem smoothMV_exact_intersection (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (smoothMVConnecting I U V hUV k)
      (HomologicalComplex.homologyMap (smoothMVDifferenceHom (I := I) U V) k) := by
  let e := smoothMVHomologyIso I U V hUV (k + 1)
  let δ := smoothMVSmallConnecting (I := I) U V k
  have hker : LinearMap.range δ.hom =
      LinearMap.ker (HomologicalComplex.homologyMap (smoothMVDifferenceHom (I := I) U V) k).hom :=
    ((smoothMVShortComplex_shortExact (I := I) U V).homology_exact₁
      (k + 1) k (by simp)).moduleCat_range_eq_ker
  intro x
  change smoothSingularHomology I (U ⊓ V : Opens M) k at x
  constructor
  · intro hx
    have hx' : x ∈ LinearMap.range δ.hom := by rw [hker]; exact hx
    obtain ⟨y, hy⟩ := hx'
    refine ⟨e.hom y, ?_⟩
    change δ (e.inv (e.hom y)) = x
    have hid := congrArg (fun f => f y) e.hom_inv_id
    exact (congrArg δ hid).trans hy
  · rintro ⟨y, rfl⟩
    have hx' : smoothMVConnecting I U V hUV k y ∈ LinearMap.range δ.hom :=
      ⟨e.inv y, rfl⟩
    rw [hker] at hx'
    exact hx'


variable (I)

/-- Projection of the product complex onto the smooth chain complex of `U`. -/
def smoothMVFst : smoothMVMiddleComplex I U V ⟶ smoothChainComplex I U where
  f n := ModuleCat.ofHom (LinearMap.fst ℝ (SmoothChain I U n) (SmoothChain I V n))
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Projection of the product complex onto the smooth chain complex of `V`. -/
def smoothMVSnd : smoothMVMiddleComplex I U V ⟶ smoothChainComplex I V where
  f n := ModuleCat.ofHom (LinearMap.snd ℝ (SmoothChain I U n) (SmoothChain I V n))
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Inclusion of the smooth chain complex of `U` into the product complex. -/
def smoothMVInl : smoothChainComplex I U ⟶ smoothMVMiddleComplex I U V where
  f n := ModuleCat.ofHom (LinearMap.inl ℝ (SmoothChain I U n) (SmoothChain I V n))
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext rfl ?_
    exact map_zero (smoothBoundary (I := I) (M := V) j)

/-- Inclusion of the smooth chain complex of `V` into the product complex. -/
def smoothMVInr : smoothChainComplex I V ⟶ smoothMVMiddleComplex I U V where
  f n := ModuleCat.ofHom (LinearMap.inr ℝ (SmoothChain I U n) (SmoothChain I V n))
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext ?_ rfl
    exact map_zero (smoothBoundary (I := I) (M := U) j)

theorem smoothMVInl_smoothMVFst : smoothMVInl I U V ≫ smoothMVFst I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smoothMVInr_smoothMVSnd : smoothMVInr I U V ≫ smoothMVSnd I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smoothMVInl_smoothMVSnd : smoothMVInl I U V ≫ smoothMVSnd I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smoothMVInr_smoothMVFst : smoothMVInr I U V ≫ smoothMVFst I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smoothMVFst_smoothMVInl_add_smoothMVSnd_smoothMVInr :
    smoothMVFst I U V ≫ smoothMVInl I U V + smoothMVSnd I U V ≫ smoothMVInr I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext (add_zero x.1) (zero_add x.2)

theorem homologyMap_smoothMVInl_smoothMVFst (n : ℕ)
    (a : smoothSingularHomology I U n) :
    (HomologicalComplex.homologyMap (smoothMVFst I U V) n).hom
      ((HomologicalComplex.homologyMap (smoothMVInl I U V) n).hom a) = a := by
  have h : HomologicalComplex.homologyMap (smoothMVInl I U V) n ≫
      HomologicalComplex.homologyMap (smoothMVFst I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, smoothMVInl_smoothMVFst, HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom a) h

theorem homologyMap_smoothMVInr_smoothMVSnd (n : ℕ)
    (b : smoothSingularHomology I V n) :
    (HomologicalComplex.homologyMap (smoothMVSnd I U V) n).hom
      ((HomologicalComplex.homologyMap (smoothMVInr I U V) n).hom b) = b := by
  have h : HomologicalComplex.homologyMap (smoothMVInr I U V) n ≫
      HomologicalComplex.homologyMap (smoothMVSnd I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, smoothMVInr_smoothMVSnd, HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom b) h

theorem homologyMap_smoothMVInl_smoothMVSnd (n : ℕ)
    (a : smoothSingularHomology I U n) :
    (HomologicalComplex.homologyMap (smoothMVSnd I U V) n).hom
      ((HomologicalComplex.homologyMap (smoothMVInl I U V) n).hom a) = 0 := by
  have h : HomologicalComplex.homologyMap (smoothMVInl I U V) n ≫
      HomologicalComplex.homologyMap (smoothMVSnd I U V) n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, smoothMVInl_smoothMVSnd, HomologicalComplex.homologyMap_zero]
  exact congrArg (fun f => f.hom a) h

theorem homologyMap_smoothMVInr_smoothMVFst (n : ℕ)
    (b : smoothSingularHomology I V n) :
    (HomologicalComplex.homologyMap (smoothMVFst I U V) n).hom
      ((HomologicalComplex.homologyMap (smoothMVInr I U V) n).hom b) = 0 := by
  have h : HomologicalComplex.homologyMap (smoothMVInr I U V) n ≫
      HomologicalComplex.homologyMap (smoothMVFst I U V) n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, smoothMVInr_smoothMVFst, HomologicalComplex.homologyMap_zero]
  exact congrArg (fun f => f.hom b) h

theorem homologyMap_smoothMVFst_smoothMVInl_add (n : ℕ) (h : (smoothMVMiddleComplex I U V).homology n) :
    (HomologicalComplex.homologyMap (smoothMVInl I U V) n).hom
        ((HomologicalComplex.homologyMap (smoothMVFst I U V) n).hom h) +
      (HomologicalComplex.homologyMap (smoothMVInr I U V) n).hom
        ((HomologicalComplex.homologyMap (smoothMVSnd I U V) n).hom h) = h := by
  have e : HomologicalComplex.homologyMap (smoothMVFst I U V) n ≫
        HomologicalComplex.homologyMap (smoothMVInl I U V) n +
      HomologicalComplex.homologyMap (smoothMVSnd I U V) n ≫
        HomologicalComplex.homologyMap (smoothMVInr I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_add, smoothMVFst_smoothMVInl_add_smoothMVSnd_smoothMVInr,
      HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom h) e

/-- The homology of the middle Mayer–Vietoris complex is `H(U) × H(V)`. -/
def smoothMVMiddleHomologyEquiv (n : ℕ) :
    (smoothMVMiddleComplex I U V).homology n ≃ₗ[ℝ]
      (smoothSingularHomology I U n × smoothSingularHomology I V n) :=
  LinearEquiv.ofLinearMap
    ((HomologicalComplex.homologyMap (smoothMVFst I U V) n).hom.prod
      (HomologicalComplex.homologyMap (smoothMVSnd I U V) n).hom)
    ((HomologicalComplex.homologyMap (smoothMVInl I U V) n).hom.coprod
      (HomologicalComplex.homologyMap (smoothMVInr I U V) n).hom)
    (by
      apply LinearMap.ext
      intro x
      refine Prod.ext ?_ ?_
      · change (HomologicalComplex.homologyMap (smoothMVFst I U V) n).hom
            ((HomologicalComplex.homologyMap (smoothMVInl I U V) n).hom x.1 +
              (HomologicalComplex.homologyMap (smoothMVInr I U V) n).hom x.2) = x.1
        rw [map_add, homologyMap_smoothMVInl_smoothMVFst, homologyMap_smoothMVInr_smoothMVFst]
        exact add_zero x.1
      · change (HomologicalComplex.homologyMap (smoothMVSnd I U V) n).hom
            ((HomologicalComplex.homologyMap (smoothMVInl I U V) n).hom x.1 +
              (HomologicalComplex.homologyMap (smoothMVInr I U V) n).hom x.2) = x.2
        rw [map_add, homologyMap_smoothMVInl_smoothMVSnd, homologyMap_smoothMVInr_smoothMVSnd]
        exact zero_add x.2)
    (by
      apply LinearMap.ext
      intro h
      exact homologyMap_smoothMVFst_smoothMVInl_add I U V n h)

theorem smoothMVMiddleHomologyEquiv_apply (n : ℕ) (h : (smoothMVMiddleComplex I U V).homology n) :
    smoothMVMiddleHomologyEquiv I U V n h =
      ((HomologicalComplex.homologyMap (smoothMVFst I U V) n).hom h,
        (HomologicalComplex.homologyMap (smoothMVSnd I U V) n).hom h) := rfl

theorem smoothMVMiddleHomologyEquiv_symm_apply (n : ℕ)
    (x : smoothSingularHomology I U n × smoothSingularHomology I V n) :
    (smoothMVMiddleHomologyEquiv I U V n).symm x =
      (HomologicalComplex.homologyMap (smoothMVInl I U V) n).hom x.1 +
        (HomologicalComplex.homologyMap (smoothMVInr I U V) n).hom x.2 := rfl


/-- The canonical difference of the two inclusions on smooth homology. -/
def smoothMVHomologyDifference (k : ℕ) :
    smoothSingularHomology I (U ⊓ V : Opens M) k →ₗ[ℝ]
      smoothSingularHomology I U k × smoothSingularHomology I V k :=
  (smoothMVMiddleHomologyEquiv I U V k).toLinearMap ∘ₗ
    (HomologicalComplex.homologyMap (smoothMVDifferenceHom (I := I) U V) k).hom

/-- The canonical sum of the two ambient inclusions on smooth homology. -/
def smoothMVHomologySum (k : ℕ) :
    smoothSingularHomology I U k × smoothSingularHomology I V k →ₗ[ℝ]
      smoothSingularHomology I M k :=
  (HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) k).hom ∘ₗ
    (smoothMVMiddleHomologyEquiv I U V k).symm.toLinearMap

/-- Mayer–Vietoris exactness at `Hₖ(U) × Hₖ(V)`. -/
theorem smoothMV_exact_product (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (smoothMVHomologyDifference I U V k) (smoothMVHomologySum I U V k) := by
  let e := smoothMVMiddleHomologyEquiv I U V k
  intro x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (smoothMV_exact_middle U V hUV k (e.symm x)).mp hx
    refine ⟨c, ?_⟩
    change e (HomologicalComplex.homologyMap (smoothMVDifferenceHom (I := I) U V) k c) = x
    rw [hc, e.apply_symm_apply]
  · rintro ⟨c, rfl⟩
    change HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) k
      (e.symm (e (HomologicalComplex.homologyMap
        (smoothMVDifferenceHom (I := I) U V) k c))) = 0
    rw [e.symm_apply_apply]
    exact (smoothMV_exact_middle U V hUV k _).mpr ⟨c, rfl⟩

/-- Mayer–Vietoris exactness `Hₖ₊₁(U) × Hₖ₊₁(V) → Hₖ₊₁(M) → Hₖ(U ∩ V)`. -/
theorem smoothMV_exact_sum_connecting (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (smoothMVHomologySum I U V (k + 1)) (smoothMVConnecting I U V hUV k) := by
  let e := smoothMVMiddleHomologyEquiv I U V (k + 1)
  intro x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (smoothMV_exact_total U V hUV k x).mp hx
    refine ⟨e c, ?_⟩
    change HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) (k + 1)
      (e.symm (e c)) = x
    rw [e.symm_apply_apply]
    exact hc
  · rintro ⟨c, rfl⟩
    exact (smoothMV_exact_total U V hUV k _).mpr ⟨e.symm c, rfl⟩

/-- Mayer–Vietoris exactness `Hₖ₊₁(M) → Hₖ(U ∩ V) → Hₖ(U) × Hₖ(V)`. -/
theorem smoothMV_exact_connecting_difference (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (smoothMVConnecting I U V hUV k) (smoothMVHomologyDifference I U V k) := by
  let e := smoothMVMiddleHomologyEquiv I U V k
  intro x
  have hz : smoothMVHomologyDifference I U V k x = 0 ↔
      HomologicalComplex.homologyMap (smoothMVDifferenceHom (I := I) U V) k x = 0 := by
    change e (HomologicalComplex.homologyMap (smoothMVDifferenceHom (I := I) U V) k x) = 0 ↔ _
    exact e.map_eq_zero_iff
  exact hz.trans (smoothMV_exact_intersection U V hUV k x)

/-- The left component of the first map is induced by the intersection inclusion. -/
theorem smoothMVDifferenceHom_fst :
    smoothMVDifferenceHom (I := I) U V ≫ smoothMVFst I U V =
      smoothChainHom (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion inf_le_left) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

/-- The right component of the first map is the negative intersection inclusion. -/
theorem smoothMVDifferenceHom_snd :
    smoothMVDifferenceHom (I := I) U V ≫ smoothMVSnd I U V =
      -smoothChainHom (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion inf_le_right) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

/-- The left summand of the second map is the ambient inclusion. -/
theorem smoothMVInl_sumTotal :
    smoothMVInl I U V ≫ smoothMVSumTotal U V =
      smoothChainHom (Subtype.val : U → M) contMDiff_subtype_val := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k c +
    smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k 0 = _
  rw [map_zero, add_zero]
  rfl

/-- The right summand of the second map is the ambient inclusion. -/
theorem smoothMVInr_sumTotal :
    smoothMVInr I U V ≫ smoothMVSumTotal U V =
      smoothChainHom (Subtype.val : V → M) contMDiff_subtype_val := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k 0 +
    smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k c = _
  rw [map_zero, zero_add]
  rfl

/-- On homology the first Mayer–Vietoris map is the difference of the actual inclusions. -/
theorem smoothMVHomologyDifference_apply (k : ℕ)
    (x : smoothSingularHomology I (U ⊓ V : Opens M) k) :
    smoothMVHomologyDifference I U V k x =
      (HomologicalComplex.homologyMap (smoothChainHom
        (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion inf_le_left)) k x,
       -HomologicalComplex.homologyMap (smoothChainHom
        (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion inf_le_right)) k x) := by
  have h1 := congrArg (fun f => f.hom x)
    (HomologicalComplex.homologyMap_comp (φ := smoothMVDifferenceHom (I := I) U V)
      (ψ := smoothMVFst I U V) (i := k))
  have h2 := congrArg (fun f => f.hom x)
    (HomologicalComplex.homologyMap_comp (φ := smoothMVDifferenceHom (I := I) U V)
      (ψ := smoothMVSnd I U V) (i := k))
  rw [smoothMVDifferenceHom_fst] at h1
  rw [smoothMVDifferenceHom_snd, HomologicalComplex.homologyMap_neg] at h2
  exact Prod.ext h1.symm h2.symm

/-- On homology the second Mayer–Vietoris map adds the actual ambient inclusions. -/
theorem smoothMVHomologySum_apply (k : ℕ)
    (x : smoothSingularHomology I U k × smoothSingularHomology I V k) :
    smoothMVHomologySum I U V k x =
      HomologicalComplex.homologyMap
        (smoothChainHom (Subtype.val : U → M) contMDiff_subtype_val) k x.1 +
      HomologicalComplex.homologyMap
        (smoothChainHom (Subtype.val : V → M) contMDiff_subtype_val) k x.2 := by
  have h1 := congrArg (fun f => f.hom x.1)
    (HomologicalComplex.homologyMap_comp (φ := smoothMVInl I U V)
      (ψ := smoothMVSumTotal (I := I) U V) (i := k))
  have h2 := congrArg (fun f => f.hom x.2)
    (HomologicalComplex.homologyMap_comp (φ := smoothMVInr I U V)
      (ψ := smoothMVSumTotal (I := I) U V) (i := k))
  rw [smoothMVInl_sumTotal] at h1
  rw [smoothMVInr_sumTotal] at h2
  change HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) k
    (HomologicalComplex.homologyMap (smoothMVInl I U V) k x.1 +
      HomologicalComplex.homologyMap (smoothMVInr I U V) k x.2) = _
  rw [map_add]
  exact congrArg₂ (· + ·) h1.symm h2.symm

/-- The Mayer–Vietoris map onto degree-zero homology is surjective. -/
theorem smoothMVHomologySum_zero_surjective (hUV : U ⊔ V = ⊤) :
    Function.Surjective (smoothMVHomologySum I U V 0) := by
  have : Epi ((smoothMVSumHom (I := I) U V).f 0) :=
    (ModuleCat.epi_iff_surjective _).mpr (smoothMVChainSum_surjective U V 0)
  have : Epi (HomologicalComplex.homologyMap (smoothMVSumHom (I := I) U V) 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by intro j; simp)
  have heq : HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) 0 =
      HomologicalComplex.homologyMap (smoothMVSumHom U V) 0 ≫
        (smoothMVHomologyIso I U V hUV 0).hom := HomologicalComplex.homologyMap_comp ..
  have hsurj : Function.Surjective
      (HomologicalComplex.homologyMap (smoothMVSumHom (I := I) U V) 0) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  intro x
  obtain ⟨c, hc⟩ := hsurj ((smoothMVHomologyIso I U V hUV 0).inv x)
  refine ⟨smoothMVMiddleHomologyEquiv I U V 0 c, ?_⟩
  change HomologicalComplex.homologyMap (smoothMVSumTotal (I := I) U V) 0
    ((smoothMVMiddleHomologyEquiv I U V 0).symm (smoothMVMiddleHomologyEquiv I U V 0 c)) = x
  rw [LinearEquiv.symm_apply_apply, heq]
  change (smoothMVHomologyIso I U V hUV 0).hom
    (HomologicalComplex.homologyMap (smoothMVSumHom U V) 0 c) = x
  rw [hc]
  exact congrArg (fun f => f x) (smoothMVHomologyIso I U V hUV 0).inv_hom_id

end IndexTheory.DeRham
