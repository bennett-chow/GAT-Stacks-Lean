/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFields
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof

/-! # Countable compact pieces of `ℛ*` inside the members of a local atlas

Proves `LimitRowGlueCenterFieldsPiecesStatement E` (`LimitRowGlueCenterFields.lean`). `ℛ*` is
Hausdorff (`ℛ* ⊆ ℛ`, `limitRowStar_subset_regularPart`, `t2Space_regularPart`), weakly locally
compact and σ-compact (`limitRowStarTopology`), hence locally compact and Lindelöf. Every
`x ∈ ℛ*` has a compact neighbourhood inside a member `W_α` containing it; countably many of
their interiors cover `ℛ*`. A compact `K ⊆ ℛ*` is covered by finitely many interiors, and
`K ∩ L_n` is compact since `K` is closed in the Hausdorff `ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open Bamler Bamler.MetricFlow
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Countable compact pieces of `ℛ*`.** -/
theorem limitRowGlueCenterFieldsPieces : LimitRowGlueCenterFieldsPiecesStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ _ A hι
  set S := limitRowStar Z φ R C M a hI hIn hcompat
  obtain ⟨hwl, hsc⟩ := limitRowStarTopology Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hT2 : T2Space S :=
    t2Space_of_subset (limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat)
  have hmem : ∀ x : S, ∃ α, (x : R.flow.SpaceTime) ∈ A.dom α := fun x =>
    mem_iUnion.1 (A.cover x.2)
  choose αx hαx using hmem
  have hnh : ∀ x : S, ∃ s ∈ 𝓝 x, s ⊆ (↑) ⁻¹' A.dom (αx x) ∧ IsCompact s := fun x =>
    local_compact_nhds (((A.dom_open _).preimage continuous_subtype_val).mem_nhds (hαx x))
  choose Ls hLsn hLsd hLsc using hnh
  obtain ⟨s, hsct, hsU⟩ := countable_cover_nhds fun x => interior_mem_nhds.2 (hLsn x)
  have hpre : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S →
      IsCompact ((↑) ⁻¹' K : Set S) := fun K hK hKS => by
    refine Subtype.isCompact_iff.2 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKS]
  rcases s.eq_empty_or_nonempty with hs0 | hsne
  · refine ⟨fun _ => Classical.choice hι, fun _ => ∅, fun _ => isCompact_empty,
      fun _ => empty_subset _, fun K _ hKS => ⟨⟨0, fun y hy => ?_⟩, fun _ => ?_⟩⟩
    · have h : (⟨y, hKS hy⟩ : S) ∈ ⋃ x ∈ s, interior (Ls x) := by rw [hsU]; exact mem_univ _
      simp [hs0] at h
    · simp
  obtain ⟨f, hf⟩ := hsct.exists_eq_range hsne
  refine ⟨fun n => αx (f n), fun n => (↑) '' Ls (f n),
    fun n => (hLsc (f n)).image continuous_subtype_val,
    fun n => image_subset_iff.2 (hLsd (f n)), fun K hK hKS => ⟨?_, fun n => ?_⟩⟩
  · obtain ⟨t, ht⟩ := (hpre K hK hKS).elim_finite_subcover (fun n => interior (Ls (f n)))
      (fun _ => isOpen_interior) (by
        intro y _
        have h : y ∈ ⋃ x ∈ s, interior (Ls x) := by rw [hsU]; exact mem_univ y
        obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 h
        rw [hf] at hx
        obtain ⟨n, rfl⟩ := hx
        exact mem_iUnion.2 ⟨n, hy⟩)
    refine ⟨t.sup id + 1, fun y hy => ?_⟩
    obtain ⟨n, hn, hyn⟩ := mem_iUnion₂.1
      (ht (show (⟨y, hKS hy⟩ : S) ∈ ((↑) ⁻¹' K : Set S) from hy))
    exact mem_iUnion₂.2 ⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn),
      ⟨⟨y, hKS hy⟩, interior_subset hyn, rfl⟩⟩
  · have hcl : IsClosed ((↑) ⁻¹' K : Set S) := (hpre K hK hKS).isClosed
    have heq : K ∩ (↑) '' Ls (f n) = (↑) '' (((↑) ⁻¹' K : Set S) ∩ Ls (f n)) := by
      ext y
      constructor
      · rintro ⟨hyK, ⟨x, hx, rfl⟩⟩
        exact ⟨x, ⟨hyK, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxK, hx⟩, rfl⟩
        exact ⟨hxK, x, hx, rfl⟩
    rw [heq]
    exact ((hLsc (f n)).inter_left hcl).image continuous_subtype_val

end RicciFlow.Bamler.Structure
