import Continuation.SignatureDisjoint.Simplex
import Continuation.SignatureSmoothNaturality.CohomologyMap

/-! Restriction and gluing of genuine smooth cochains over a disjoint open family. -/
noncomputable section
open Manifold CategoryTheory TopologicalSpace Function
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} (U : ι → Opens M)


/-- Restriction of smooth singular cochains from `⨆ i, U i` to each `U i`. -/
def sdjRestrict (k : ℕ) :
    SmoothCochain I (⨆ i, U i : Opens M) k →ₗ[ℝ] ∀ i, SmoothCochain I (U i) k :=
  LinearMap.pi fun i => homCochainPullback (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k

theorem sdjRestrict_apply (k : ℕ) (c : SmoothCochain I (⨆ i, U i : Opens M) k) (i : ι) :
    sdjRestrict I U k c i =
      homCochainPullback (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k c :=
  rfl

/-- Restriction of cochains commutes with the coboundary. -/
theorem sdjRestrict_smoothCoboundary (k : ℕ) (c : SmoothCochain I (⨆ i, U i : Opens M) k) :
    sdjRestrict I U (k + 1) (smoothCoboundary k c) =
      fun i => smoothCoboundary k (sdjRestrict I U k c i) :=
  funext fun i => (smoothCoboundary_homCochainPullback
    (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k c).symm

variable {U}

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
  change homCochainPullback _ _ k c (sdjLift I σ (sdjIndex I hU σ) (sdjIndex_spec I hU σ)) = c σ
  rw [homCochainPullback_apply, sdjLift_pushforward]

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

end IndexTheory.DeRham
