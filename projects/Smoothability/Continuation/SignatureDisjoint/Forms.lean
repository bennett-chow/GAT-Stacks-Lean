import Continuation.SignatureDisjoint.FormOpen
import Continuation.SignatureDisjoint.Opens

/-! Gluing of original smooth differential forms over pairwise disjoint opens. -/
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
  {ι : Type*} (U : ι → Opens M)

/-- Restriction of forms from `⨆ i, U i` to each `U i`. -/
def djRestrict (n : ℕ) :
    DifferentialForm I (⨆ i, U i : Opens M) n →ₗ[ℝ] ∀ i, DifferentialForm I (U i) n :=
  LinearMap.pi fun i => restrictIncl I (le_iSup U i) n

theorem djRestrict_apply (n : ℕ) (η : DifferentialForm I (⨆ i, U i : Opens M) n) (i : ι) :
    djRestrict I U n η i = restrictIncl I (le_iSup U i) n η := rfl

/-- The raw glued family of a family of forms on the `U i`. -/
def djGlueRaw {n : ℕ} (α : ∀ i, DifferentialForm I (U i) n) (x : M) : E [⋀^Fin n]→L[ℝ] ℝ :=
  open Classical in if h : ∃ i, x ∈ U i then extendByZero I (α h.choose) x else 0

variable {U}

theorem djGlueRaw_of_mem (hU : Pairwise (Disjoint on U)) {n : ℕ}
    (α : ∀ i, DifferentialForm I (U i) n) {x : M} {i : ι} (hx : x ∈ U i) :
    djGlueRaw I U α x = extendByZero I (α i) x := by
  have h : ∃ j, x ∈ U j := ⟨i, hx⟩
  have hc : h.choose = i := eq_of_mem_of_mem_of_pairwiseDisjoint hU h.choose_spec hx
  unfold djGlueRaw
  rw [dite_eq_left h, hc]

theorem contMDiffAt_formCoord_djGlueRaw (hU : Pairwise (Disjoint on U)) {n : ℕ}
    (α : ∀ i, DifferentialForm I (U i) n) {x : M} (hx : x ∈ (⨆ i, U i : Opens M)) :
    ContMDiffAt I 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ) ∞ (formCoord I x (djGlueRaw I U α)) x := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  refine (contMDiffAt_formCoord_extendByZero I (α i) hi).congr_of_eventuallyEq ?_
  filter_upwards [(U i).isOpen.mem_nhds hi] with z hz
  exact formCoord_apply_congr I (djGlueRaw_of_mem I hU α hz)

/-- Gluing a family of forms on pairwise disjoint open sets. -/
def djGlue (hU : Pairwise (Disjoint on U)) {n : ℕ} (α : ∀ i, DifferentialForm I (U i) n) :
    DifferentialForm I (⨆ i, U i : Opens M) n :=
  formOnOpensOfCoord I (⨆ i, U i) (djGlueRaw I U α)
    (fun _ hx => contMDiffAt_formCoord_djGlueRaw I hU α hx)

theorem restrictIncl_djGlue (hU : Pairwise (Disjoint on U)) {n : ℕ}
    (α : ∀ i, DifferentialForm I (U i) n) (i : ι) :
    restrictIncl I (le_iSup U i) n (djGlue I hU α) = α i := by
  apply ContMDiffSection.ext
  intro q
  exact (restrictIncl_apply I _ _ q).trans
    ((extendByZero_of_mem I _ (le_iSup U i q.2)).trans
      ((djGlueRaw_of_mem I hU α q.2).trans (extendByZero_val I (α i) q)))

theorem djRestrict_djGlue (hU : Pairwise (Disjoint on U)) {n : ℕ}
    (α : ∀ i, DifferentialForm I (U i) n) : djRestrict I U n (djGlue I hU α) = α :=
  funext fun i => restrictIncl_djGlue I hU α i

theorem djRestrict_injective (n : ℕ) : Function.Injective (djRestrict I U n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro η hη
  apply ContMDiffSection.ext
  intro p
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp p.2
  have h := congrArg (fun φ => φ i ⟨p, hi⟩) hη
  exact (extendByZero_val I η p).symm.trans
    ((restrictIncl_apply I (le_iSup U i) η ⟨p, hi⟩).symm.trans h)

theorem djRestrict_surjective (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    Function.Surjective (djRestrict I U n) :=
  fun α => ⟨djGlue I hU α, djRestrict_djGlue I hU α⟩

/-- Restriction is a linear isomorphism `Ω^n(⨆ i, U i) ≃ Π i, Ω^n(U i)` for pairwise disjoint
open sets. -/
def djRestrictEquiv (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    DifferentialForm I (⨆ i, U i : Opens M) n ≃ₗ[ℝ] ∀ i, DifferentialForm I (U i) n :=
  LinearEquiv.ofBijective (djRestrict I U n)
    ⟨djRestrict_injective I n, djRestrict_surjective I hU n⟩

theorem djRestrictEquiv_apply (hU : Pairwise (Disjoint on U)) (n : ℕ)
    (η : DifferentialForm I (⨆ i, U i : Opens M) n) :
    djRestrictEquiv I hU n η = djRestrict I U n η := rfl

variable [BoundarylessManifold I M]

/-- The restriction isomorphism commutes with the exterior derivative. -/
theorem djRestrict_exteriorDerivative (n : ℕ) (η : DifferentialForm I (⨆ i, U i : Opens M) n) :
    djRestrict I U (n + 1) (exteriorDerivative η) =
      fun i => exteriorDerivative (djRestrict I U n η i) :=
  funext fun i => (exteriorDerivative_restrictIncl I (le_iSup U i) η).symm
end IndexTheory.DeRham
