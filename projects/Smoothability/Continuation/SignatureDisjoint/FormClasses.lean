import Continuation.SignatureDisjoint.Forms
import Continuation.SignatureDisjoint.ClosedPullback

/-! Original de Rham cohomology on pairwise disjoint opens via the actual pullbacks. -/
noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

universe u v w

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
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
end IndexTheory.DeRham
