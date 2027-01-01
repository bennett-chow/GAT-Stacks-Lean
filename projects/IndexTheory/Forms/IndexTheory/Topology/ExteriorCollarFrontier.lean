import IndexTheory.Topology.ExteriorCollarRadius

/-! # Interior and frontier of actual collar truncations -/
noncomputable section
open Set ContinuousMap
open scoped Topology

namespace IndexTheory
variable {M L : Type*} [TopologicalSpace M] [TopologicalSpace L] {K : Set M}

private def collarRay (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (z : L) (r : ℝ) : M :=
  e (z, ⟨max 0 r, by exact le_max_left (0 : ℝ) r⟩)

private theorem continuous_collarRay
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (z : L) : Continuous (collarRay e z) :=
  continuous_subtype_val.comp (e.continuous.comp
    (continuous_const.prodMk ((continuous_const.max continuous_id).subtype_mk _)))

private theorem radius_collarRay
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (z : L) (r : ℝ) : exteriorCollarRadius e (collarRay e z r) = max 0 r :=
  exteriorCollarRadius_apply e hzero _

theorem interior_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {R : ℝ} (hR : 0 < R) :
    interior (exteriorCollarTruncation e R) = {x | exteriorCollarRadius e x < R} := by
  have hsub := exteriorCollarTruncation_eq_radius_sublevel e hzero hR.le
  apply Subset.antisymm
  · intro x hx
    have hxle : exteriorCollarRadius e x ≤ R := by
      have := interior_subset hx
      rwa [hsub] at this
    by_contra hn
    have heq : exteriorCollarRadius e x = R := le_antisymm hxle (le_of_not_gt hn)
    have hxK : x ∉ K := by
      intro hxK
      rw [exteriorCollarRadius_of_mem e hxK] at heq
      exact (ne_of_gt hR) heq.symm
    let y : ↥((interior K)ᶜ) := ⟨x, fun hi => hxK (interior_subset hi)⟩
    let z := (e.symm y).1
    have hr : (e.symm y).2.val = R := by
      have hh := exteriorCollarRadius_apply e hzero (e.symm y)
      rw [e.apply_symm_apply] at hh
      exact hh.symm.trans heq
    have hfx : collarRay e z R = x := by
      have hq : (z, (⟨max 0 R, by exact le_max_left 0 R⟩ : Ici (0 : ℝ))) = e.symm y := by
        apply Prod.ext
        · rfl
        apply Subtype.ext
        exact (max_eq_right hR.le).trans hr.symm
      change (e _ : M) = x
      rw [hq, e.apply_symm_apply]
    have hpre : collarRay e z ⁻¹' exteriorCollarTruncation e R = Iic R := by
      ext t
      rw [hsub]
      change exteriorCollarRadius e (collarRay e z t) ≤ R ↔ t ≤ R
      rw [radius_collarRay e hzero, max_le_iff]
      exact and_iff_right hR.le
    have ht : R ∈ interior (collarRay e z ⁻¹' exteriorCollarTruncation e R) :=
      preimage_interior_subset_interior_preimage (continuous_collarRay e z)
        (show collarRay e z R ∈ interior (exteriorCollarTruncation e R) by rwa [hfx])
    rw [hpre, interior_Iic] at ht
    exact (lt_irrefl R) ht
  · rw [hsub]
    exact interior_maximal (fun _ hx => (show exteriorCollarRadius e _ < R from hx).le)
      (isOpen_lt (continuous_exteriorCollarRadius hK e hzero) continuous_const)

/-- The frontier is exactly the actual radius slice, with no residual seam. -/
theorem frontier_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {R : ℝ} (hR : 0 < R) :
    frontier (exteriorCollarTruncation e R) =
      range (fun z : L => (e (z, ⟨R, by exact hR.le⟩) : M)) := by
  rw [(isClosed_exteriorCollarTruncation hK e hzero hR.le).frontier_eq,
    interior_exteriorCollarTruncation hK e hzero hR,
    exteriorCollarTruncation_eq_radius_sublevel e hzero hR.le]
  ext x
  constructor
  · intro hx
    have heq : exteriorCollarRadius e x = R := le_antisymm hx.1 (le_of_not_gt hx.2)
    have hxK : x ∉ K := by
      intro hxK
      rw [exteriorCollarRadius_of_mem e hxK] at heq
      exact (ne_of_gt hR) heq.symm
    let y : ↥((interior K)ᶜ) := ⟨x, fun hi => hxK (interior_subset hi)⟩
    refine ⟨(e.symm y).1, ?_⟩
    have hr : (e.symm y).2.val = R := by
      have hh := exteriorCollarRadius_apply e hzero (e.symm y)
      rw [e.apply_symm_apply] at hh
      exact hh.symm.trans heq
    have hq : ((e.symm y).1, (⟨R, by exact hR.le⟩ : Ici (0 : ℝ))) = e.symm y :=
      Prod.ext rfl (Subtype.ext hr.symm)
    change (e ((e.symm y).1, ⟨R, by exact hR.le⟩) : M) = x
    rw [hq, e.apply_symm_apply]
  · rintro ⟨z, rfl⟩
    simp only [mem_sdiff, mem_ofPred_eq, exteriorCollarRadius_apply e hzero,
      le_refl, lt_self_iff_false, not_false_eq_true, and_self]

theorem closure_interior_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {R : ℝ} (hR : 0 < R) :
    closure (interior (exteriorCollarTruncation e R)) = exteriorCollarTruncation e R := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset
      (isClosed_exteriorCollarTruncation hK e hzero hR.le)
  · intro x hx
    by_cases hi : x ∈ interior (exteriorCollarTruncation e R)
    · exact subset_closure hi
    · have hf : x ∈ frontier (exteriorCollarTruncation e R) := ⟨subset_closure hx, hi⟩
      rw [frontier_exteriorCollarTruncation hK e hzero hR] at hf
      obtain ⟨z, rfl⟩ := hf
      have himage : collarRay e z '' Iio R ⊆ interior (exteriorCollarTruncation e R) := by
        rintro _ ⟨r, hr, rfl⟩
        rw [interior_exteriorCollarTruncation hK e hzero hR]
        change exteriorCollarRadius e (collarRay e z r) < R
        rw [radius_collarRay e hzero, max_lt_iff]
        exact ⟨hR, hr⟩
      have hlim : collarRay e z R ∈ closure (collarRay e z '' Iio R) := by
        apply image_closure_subset_closure_image (continuous_collarRay e z)
        exact ⟨R, by rw [closure_Iio]; exact le_refl R, rfl⟩
      have h := closure_mono himage hlim
      simpa only [collarRay, max_eq_right hR.le] using h

end IndexTheory
