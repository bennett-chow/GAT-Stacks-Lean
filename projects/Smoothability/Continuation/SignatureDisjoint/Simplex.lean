import Continuation.SignatureDisjoint.Opens
import Continuation.SignatureUnifiedDeRham.SimplexIntegral
import Continuation.SignatureSmoothNaturality.OpenSimplex

/-! Each original smooth simplex in a disjoint union factors through a unique member. -/
noncomputable section
open Manifold CategoryTheory TopologicalSpace Function
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} (U : ι → Opens M)

variable {U}

/-- A smooth simplex of `⨆ i, U i` has connected image, so it lies in a single `U i`. -/
theorem exists_forall_mem_of_smoothSimplex (hU : Pairwise (Disjoint on U)) {k : ℕ}
    (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) : ∃ i, ∀ x, (σ.1 x : M) ∈ U i := by
  obtain ⟨i₀, hi₀⟩ := Opens.mem_iSup.1 (σ.1 ⟨0, zero_mem_stdSimplexAff k⟩).2
  refine ⟨i₀, fun x => ?_⟩
  have hpre : IsPreconnected (σ.extension '' stdSimplexAff k) :=
    (convex_stdSimplexAff k).isPreconnected.image _
      (σ.contMDiffOn_extension.continuousOn.mono σ.stdSimplexAff_subset_extensionDomain)
  have hu : IsOpen {y : (⨆ i, U i : Opens M) | (y : M) ∈ U i₀} :=
    (U i₀).isOpen.preimage continuous_subtype_val
  have hv : IsOpen {y : (⨆ i, U i : Opens M) | ∃ j ≠ i₀, (y : M) ∈ U j} := by
    have : {y : (⨆ i, U i : Opens M) | ∃ j ≠ i₀, (y : M) ∈ U j} =
        ⋃ j ∈ {j | j ≠ i₀}, Subtype.val ⁻¹' (U j : Set M) := by
      ext y
      simp
    rw [this]
    exact isOpen_biUnion fun j _ => (U j).isOpen.preimage continuous_subtype_val
  have huv : Disjoint {y : (⨆ i, U i : Opens M) | (y : M) ∈ U i₀}
      {y : (⨆ i, U i : Opens M) | ∃ j ≠ i₀, (y : M) ∈ U j} := by
    rw [Set.disjoint_left]
    rintro y hyu ⟨j, hj, hyj⟩
    exact hj (eq_of_mem_of_mem_of_pairwiseDisjoint hU hyj hyu)
  have hcov : σ.extension '' stdSimplexAff k ⊆ {y : (⨆ i, U i : Opens M) | (y : M) ∈ U i₀} ∪
      {y : (⨆ i, U i : Opens M) | ∃ j ≠ i₀, (y : M) ∈ U j} := by
    rintro _ ⟨z, -, rfl⟩
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (σ.extension z).2
    by_cases h : j = i₀
    · left
      subst h
      exact hj
    · right
      exact ⟨j, h, hj⟩
  have hne : (σ.extension '' stdSimplexAff k ∩
      {y : (⨆ i, U i : Opens M) | (y : M) ∈ U i₀}).Nonempty := by
    refine ⟨σ.extension 0, ⟨0, zero_mem_stdSimplexAff k, rfl⟩, ?_⟩
    change ((σ.extension 0 : (⨆ i, U i : Opens M)) : M) ∈ U i₀
    rw [σ.extension_apply ⟨0, zero_mem_stdSimplexAff k⟩]
    exact hi₀
  have hx := hpre.subset_left_of_subset_union hu hv huv hcov hne ⟨x.1, x.2, rfl⟩
  have hx' : ((σ.extension x : (⨆ i, U i : Opens M)) : M) ∈ U i₀ := hx
  rwa [σ.extension_apply x] at hx'

/-- A smooth simplex of `⨆ i, U i` with values in `U i`, as a smooth simplex of `U i`. -/
def sdjLift {k : ℕ} (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) (i : ι)
    (h : ∀ x, (σ.1 x : M) ∈ U i) : SmoothSimplex I (U i) k :=
  (σ.pushforward Subtype.val contMDiff_subtype_val).restrict (U i) h

theorem sdjLift_pushforward {k : ℕ} (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) (i : ι)
    (h : ∀ x, (σ.1 x : M) ∈ U i) :
    (sdjLift I σ i h).pushforward (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) = σ :=
  SmoothSimplex.ext fun _ => rfl

theorem sdjLift_of_pushforward {k : ℕ} {i : ι} (τ : SmoothSimplex I (U i) k)
    (h : ∀ x, ((τ.pushforward (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _)).1 x : M) ∈
      U i) :
    sdjLift I (τ.pushforward (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _)) i h = τ :=
  SmoothSimplex.ext fun _ => rfl

/-- The open set of the family containing a smooth simplex of `⨆ i, U i`. -/
def sdjIndex (hU : Pairwise (Disjoint on U)) {k : ℕ} (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) :
    ι :=
  (exists_forall_mem_of_smoothSimplex I hU σ).choose

theorem sdjIndex_spec (hU : Pairwise (Disjoint on U)) {k : ℕ}
    (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) : ∀ x, (σ.1 x : M) ∈ U (sdjIndex I hU σ) :=
  (exists_forall_mem_of_smoothSimplex I hU σ).choose_spec

theorem sdjIndex_eq (hU : Pairwise (Disjoint on U)) {k : ℕ}
    (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) {i : ι} (h : ∀ x, (σ.1 x : M) ∈ U i) :
    sdjIndex I hU σ = i :=
  eq_of_mem_of_mem_of_pairwiseDisjoint hU (sdjIndex_spec I hU σ ⟨0, zero_mem_stdSimplexAff k⟩)
    (h ⟨0, zero_mem_stdSimplexAff k⟩)

end IndexTheory.DeRham
