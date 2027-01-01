import Continuation.SignatureDisjoint.Cochains

/-! Smooth singular cohomology on a disjoint union via the canonical pullbacks. -/
noncomputable section
open Manifold CategoryTheory TopologicalSpace Function
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} (U : ι → Opens M)

/-- Restriction in smooth singular cohomology `H^k(⨆ i, U i) → Π i, H^k(U i)`. -/
def sdjRestrictCoh (k : ℕ) :
    smoothSingularCohomology I (⨆ i, U i : Opens M) k →ₗ[ℝ]
      ∀ i, smoothSingularCohomology I (U i) k :=
  LinearMap.pi fun i =>
    homCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k

theorem sdjRestrictCoh_apply (k : ℕ) (c : smoothSingularCohomology I (⨆ i, U i : Opens M) k)
    (i : ι) :
    sdjRestrictCoh I U k c i =
      homCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k c :=
  rfl

variable {U}

theorem sdjRestrictCoh_smoothCocycleClass (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := (⨆ i, U i : Opens M)) k).ker) (i : ι) :
    sdjRestrictCoh I U k (smoothCocycleClass k α) i =
      smoothCocycleClass k
        (smoothCocyclesPullback (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k α) :=
  homCohomologyMap_smoothCocycleClass _ _ k α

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
  have hres : ∀ i, smoothCocycleClass k (smoothCocyclesPullback (Opens.inclusion (le_iSup U i))
      (contMDiff_inclusion _) k ζ) = 0 := fun i =>
    (sdjRestrictCoh_smoothCocycleClass I k ζ i).symm.trans (congrFun hc i)
  cases k with
  | zero =>
    have h0 : (ζ : SmoothCochain I (⨆ i, U i : Opens M) 0) = 0 := by
      apply sdjRestrict_injective I hU 0
      rw [map_zero]
      funext i
      exact congrArg Subtype.val
        (homCocycleClass_zero_injective ((hres i).trans (map_zero _).symm))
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
      homCohomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k c :=
  rfl

end IndexTheory.DeRham
