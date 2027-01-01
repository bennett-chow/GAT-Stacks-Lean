import IndexTheory.Topology.ExteriorCollarRetraction
import Mathlib.Topology.Order.Compact

/-! # Compact truncations of an exterior product collar -/
noncomputable section
open Set ContinuousMap
open scoped Topology

namespace IndexTheory
variable {M L : Type*} [TopologicalSpace M] [TopologicalSpace L] {K : Set M}

/-- The core together with the part of its actual exterior collar up to radius
`R`. Radius zero denotes the gluing boundary of the collar. -/
def exteriorCollarTruncation (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (R : ℝ) : Set M :=
  K ∪ (fun q : L × Ici (0 : ℝ) => (e q : M)) '' {q | q.2.val ≤ R}

theorem subset_exteriorCollarTruncation
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (R : ℝ) :
    K ⊆ exteriorCollarTruncation e R := subset_union_left

theorem monotone_exteriorCollarTruncation
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) :
    Monotone (exteriorCollarTruncation e) := by
  intro R S hRS
  exact union_subset_union_right K (image_mono fun _ hq => le_trans hq hRS)

theorem isCompact_exteriorCollarTruncation [CompactSpace L]
    (hK : IsCompact K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (R : ℝ) :
    IsCompact (exteriorCollarTruncation e R) := by
  let f : L × Icc (0 : ℝ) R → M := fun q => (e (q.1, ⟨q.2.val, q.2.property.1⟩) : M)
  have hf : Continuous f :=
    continuous_subtype_val.comp (e.continuous.comp
      (continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)))
  have heq : (fun q : L × Ici (0 : ℝ) => (e q : M)) '' {q | q.2.val ≤ R} = range f := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, ⟨q.2.val, q.2.property, hq⟩), rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1, ⟨q.2.val, q.2.property.1⟩), q.2.property.2, rfl⟩
  unfold exteriorCollarTruncation
  rw [heq]
  exact hK.union (isCompact_range hf)

theorem iUnion_exteriorCollarTruncation
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) :
    (⋃ R : ℝ, exteriorCollarTruncation e R) = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_iUnion]
  by_cases hx : x ∈ K
  · exact ⟨0, Or.inl hx⟩
  · let y : ↥((interior K)ᶜ) := ⟨x, fun hi => hx (interior_subset hi)⟩
    refine ⟨(e.symm y).2.val, Or.inr ⟨e.symm y, by simp, ?_⟩⟩
    exact congrArg Subtype.val (e.apply_symm_apply y)

/-- The explicit collar contraction restricts to every truncation.
Its inverse map is the actual inclusion of the original core. -/
theorem exists_homotopyEquiv_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : L, (e (z, ⟨0, by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (R : ℝ) :
    ∃ F : (exteriorCollarTruncation e R) ≃ₕ K,
      ∀ x : K, (F.symm x : M) = (x : M) := by
  obtain ⟨r, H, hformula⟩ :=
    exists_deformationRetraction_of_exterior_collar hK e hboundary hzero
  let S := exteriorCollarTruncation e R
  have hpreserve (t : unitInterval) (x : S) : H (t, x.val) ∈ S := by
    rcases x.property with hx | ⟨q, hq, heq⟩
    · exact Or.inl ((H.eq_fst t hx) ▸ hx)
    · rw [← heq, hformula]
      refine Or.inr ⟨(q.1, ⟨(1 - t.val) * q.2.val,
        mul_nonneg (sub_nonneg.mpr t.property.2) q.2.property⟩), ?_, rfl⟩
      have ht : 1 - t.val ≤ 1 := sub_le_self 1 t.property.1
      exact le_trans (mul_le_of_le_one_left q.2.property ht) hq
  let rS : C(S, K) := r.comp ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(K, S) := ⟨fun x => ⟨x.val, subset_exteriorCollarTruncation e R x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let HS : Homotopy (ContinuousMap.id S) (i.comp rS) :=
    { toFun := fun p => ⟨H (p.1, p.2.val), hpreserve p.1 p.2⟩
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (H.apply_zero x.val)
      map_one_left := fun x => Subtype.ext (H.apply_one x.val) }
  have hri : rS.comp i = ContinuousMap.id K := by
    ext x
    exact (H.eq_snd 0 x.property).symm.trans (H.apply_zero x.val)
  refine ⟨⟨rS, i, ⟨HS.symm⟩, ?_⟩, fun _ => rfl⟩
  rw [hri]

end IndexTheory
