import IndexTheory.Topology.ExteriorCollarTruncation

/-! # The radius function of an actual exterior collar -/
noncomputable section
open Set ContinuousMap
open scoped Topology

namespace IndexTheory
variable {M L : Type*} [TopologicalSpace M] [TopologicalSpace L] {K : Set M}

/-- The collar coordinate, extended by zero over the actual core. -/
def exteriorCollarRadius (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ K then 0
  else (e.symm ⟨x, fun hi => hx (interior_subset hi)⟩).2.val

theorem exteriorCollarRadius_of_mem
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) {x : M} (hx : x ∈ K) :
    exteriorCollarRadius e x = 0 := by
  simp only [exteriorCollarRadius, dite_eq_left hx]

theorem exteriorCollarRadius_apply
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (q : L × Ici (0 : ℝ)) : exteriorCollarRadius e (e q) = q.2.val := by
  by_cases hq : (e q : M) ∈ K
  · rw [exteriorCollarRadius_of_mem e hq]
    simpa only [e.symm_apply_apply] using (hzero (e q) hq).symm
  · simp only [exteriorCollarRadius, dite_eq_right hq, e.symm_apply_apply]

theorem continuous_exteriorCollarRadius
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0) :
    Continuous (exteriorCollarRadius e) := by
  have hcore : ContinuousOn (exteriorCollarRadius e) K := by
    apply continuousOn_const.congr
    intro x hx
    exact exteriorCollarRadius_of_mem e hx
  have hend : ContinuousOn (exteriorCollarRadius e) (interior K)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : ((interior K)ᶜ).domRestrict (exteriorCollarRadius e) =
        fun x => (e.symm x).2.val := by
      funext x
      change exteriorCollarRadius e (x : M) = _
      have hx := exteriorCollarRadius_apply e hzero (e.symm x)
      simpa only [e.apply_symm_apply] using hx
    rw [heq]
    exact e.symm.continuous.snd.subtype_val
  have hcover : K ∪ (interior K)ᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    exact or_not_of_imp (fun hx => interior_subset hx)
  rw [← continuousOn_univ, ← hcover]
  exact hcore.union_of_isClosed hend hK isOpen_interior.isClosed_compl

/-- Coordinate truncations are actual sublevel sets of the continuous radius. -/
theorem exteriorCollarTruncation_eq_radius_sublevel
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    exteriorCollarTruncation e R = {x | exteriorCollarRadius e x ≤ R} := by
  ext x
  constructor
  · rintro (hx | ⟨q, hq, rfl⟩)
    · simpa only [mem_ofPred_eq, exteriorCollarRadius_of_mem e hx] using hR
    · simpa only [mem_ofPred_eq, exteriorCollarRadius_apply e hzero] using hq
  · intro hx
    by_cases hK : x ∈ K
    · exact Or.inl hK
    · let y : ↥((interior K)ᶜ) := ⟨x, fun hi => hK (interior_subset hi)⟩
      refine Or.inr ⟨e.symm y, ?_, congrArg Subtype.val (e.apply_symm_apply y)⟩
      simpa only [mem_ofPred_eq, exteriorCollarRadius, dite_eq_right hK] using hx

theorem isClosed_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {R : ℝ} (hR : 0 ≤ R) : IsClosed (exteriorCollarTruncation e R) := by
  rw [exteriorCollarTruncation_eq_radius_sublevel e hzero hR]
  exact isClosed_le (continuous_exteriorCollarRadius hK e hzero) continuous_const

/-- A positive truncation contains the entire core in its ambient interior. -/
theorem subset_interior_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {R : ℝ} (hR : 0 < R) : K ⊆ interior (exteriorCollarTruncation e R) := by
  rw [exteriorCollarTruncation_eq_radius_sublevel e hzero hR.le]
  have hopen : IsOpen {x | exteriorCollarRadius e x < R} :=
    isOpen_lt (continuous_exteriorCollarRadius hK e hzero) continuous_const
  intro x hx
  apply (interior_mono (show {x | exteriorCollarRadius e x < R} ⊆
      {x | exteriorCollarRadius e x ≤ R} from fun _ h => (show exteriorCollarRadius e _ < R from h).le))
  rw [hopen.interior_eq]
  simpa only [mem_ofPred_eq, exteriorCollarRadius_of_mem e hx] using hR

end IndexTheory
