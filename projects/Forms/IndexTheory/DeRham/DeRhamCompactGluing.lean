import DifferentialGeometry.Topology.Manifold.CompactSectionExtension
import IndexTheory.DeRham.DeRhamMayerVietoris

/-! # Gluing smooth forms along a compact set -/
noncomputable section
open Classical Bundle Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle
namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {k : ℕ}

/-- Smooth forms agreeing on the part of their overlap in a compact set admit a compactly
supported global extension agreeing with both forms throughout that compact set. -/
theorem exists_form_eqOn_of_compact_cover {K : Set M} (hK : IsCompact K)
    (U V : Opens M) (hcover : K ⊆ (U : Set M) ∪ V)
    (α : DifferentialForm I U k) (β : DifferentialForm I V k)
    (hagree : ∀ x ∈ K, ∀ hU : x ∈ U, ∀ hV : x ∈ V, α ⟨x,hU⟩ = β ⟨x,hV⟩) :
    ∃ γ : DifferentialForm I M k, IsCompact (closure {x | γ x ≠ 0}) ∧
      (∀ x ∈ K, ∀ hU : x ∈ U, γ x = α ⟨x,hU⟩) ∧
      (∀ x ∈ K, ∀ hV : x ∈ V, γ x = β ⟨x,hV⟩) := by
  let s : M → E [⋀^Fin k]→L[ℝ] ℝ := fun x =>
    if hx : x ∈ U then α ⟨x,hx⟩ else extendByZero I β x
  have hsU {x : M} (hx : x ∈ U) : s x = α ⟨x,hx⟩ := by
    dsimp only [s]
    exact dite_eq_left hx
  have hsV {x : M} (hx : x ∈ K) (hV : x ∈ V) : s x = β ⟨x,hV⟩ := by
    by_cases hU : x ∈ U
    · exact (hsU hU).trans (hagree x hx hU hV)
    · dsimp only [s]
      exact (dite_eq_right hU).trans (extendByZero_of_mem I β hV)
  have hloc : ∀ x ∈ K, ∃ A ∈ 𝓝 x,
      ∃ l : ∀ y, Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I)
          ℝ (Bundle.Trivial M ℝ) y,
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y,l y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I)
              ℝ (Bundle.Trivial M ℝ)))) A ∧
        ∀ y ∈ A, y ∈ K → l y = s y := by
    intro x hx
    rcases hcover hx with hU | hV
    · refine ⟨U,U.isOpen.mem_nhds hU,extendByZero I α,?_,?_⟩
      · intro y hy
        exact ((contMDiffAt_section_iff_formCoord I _ y).mpr
          (contMDiffAt_formCoord_extendByZero I α hy)).contMDiffWithinAt
      · intro y hy _
        exact (extendByZero_of_mem I α hy).trans (hsU hy).symm
    · refine ⟨V,V.isOpen.mem_nhds hV,extendByZero I β,?_,?_⟩
      · intro y hy
        exact ((contMDiffAt_section_iff_formCoord I _ y).mpr
          (contMDiffAt_formCoord_extendByZero I β hy)).contMDiffWithinAt
      · intro y hy hyK
        exact (extendByZero_of_mem I β hy).trans (hsV hyK hy).symm
  obtain ⟨γ,hγ,heq⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffSection_eqOn_of_isCompact_of_local
      (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I)
        ℝ (Bundle.Trivial M ℝ)) (m := ⊤) hK s hloc
  refine ⟨γ,hγ,?_,?_⟩
  · intro x hx hU
    exact (heq x hx).trans (hsU hU)
  · intro x hx hV
    exact (heq x hx).trans (hsV hx hV)

end IndexTheory.DeRham
end
