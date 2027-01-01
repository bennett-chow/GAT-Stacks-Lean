import Continuation.SignatureSmoothSubdivision.SmallChains

/-! Smooth chains for the two-open cover split into chains carried by each member. -/

noncomputable section
open Manifold TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (U V : Opens M)

/-- The two open sets `U, V` as a family of subsets of `M`. -/
def smvFamily : Bool → Set M :=
  fun b => cond b (U : Set M) V

variable {U V} in
theorem isSmall_smvFamily_iff {k : ℕ} (σ : SmoothSimplex I M k) :
    σ.IsSmall (smvFamily U V) ↔ (∀ x, σ.1 x ∈ U) ∨ (∀ x, σ.1 x ∈ V) := by
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

theorem smvFamily_isOpen : ∀ b, IsOpen (smvFamily U V b) := by
  intro b
  cases b
  · exact V.isOpen
  · exact U.isOpen

theorem smvFamily_cover (hUV : U ⊔ V = ⊤) : ∀ x, ∃ b, x ∈ smvFamily U V b := by
  intro x
  have hx : x ∈ U ⊔ V := by
    rw [hUV]
    trivial
  rcases Opens.mem_sup.1 hx with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- A small chain for the cover `{U, V}` splits into a chain in `U` and a chain in `V`. -/
theorem exists_split_smallChains {U V : Opens M} {k : ℕ} {s : SmoothChain I M k}
    (hs : s ∈ smallChains I (smvFamily U V) k) :
    ∃ sU ∈ chainsIn I (U : Set M) k, ∃ sV ∈ chainsIn I (V : Set M) k, s = sU + sV := by
  classical
  refine ⟨s.filter (fun σ => ∀ x, σ.1 x ∈ U), ?_, s - s.filter (fun σ => ∀ x, σ.1 x ∈ U), ?_,
    by abel⟩
  · rw [chainsIn, Finsupp.mem_supported']
    intro σ hσ
    rw [Finsupp.filter_apply, ite_eq_right_iff]
    exact fun h => absurd h hσ
  · rw [chainsIn, Finsupp.mem_supported']
    intro σ hσ
    rw [Finsupp.sub_apply, Finsupp.filter_apply]
    by_cases hU : ∀ x, σ.1 x ∈ U
    · simp [hU]
    · have hs0 : s σ = 0 := by
        rw [smallChains, Finsupp.mem_supported'] at hs
        refine hs σ fun hsm => ?_
        rcases (isSmall_smvFamily_iff σ).mp hsm with h | h
        · exact hU h
        · exact hσ h
      simp [hs0]

end IndexTheory.DeRham
