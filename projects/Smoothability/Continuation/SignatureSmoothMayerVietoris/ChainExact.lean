import Continuation.SignatureSmoothMayerVietoris.OpenSupport
import Continuation.SignatureSmoothMayerVietoris.TwoOpens
import Continuation.SignatureSmoothNaturality.Composition

/-! Degreewise exactness of the signed intersection and union maps on native smooth chains. -/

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

end IndexTheory.DeRham
