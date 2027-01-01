import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Retraction of an exterior collar onto its compact core -/
noncomputable section
open Set ContinuousMap
open scoped Topology

namespace IndexTheory

variable {M L : Type*} [TopologicalSpace M] [TopologicalSpace L] {K : Set M}

/-- A closed core with a genuine closed exterior product collar is a strong
deformation retract. The returned homotopy fixes the actual inclusion of the
core, including the gluing boundary. -/
theorem exists_deformationRetraction_of_exterior_collar
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : L, (e (z, ⟨0, by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0) :
    ∃ r : C(M, K), ∃ H : HomotopyRel (ContinuousMap.id M)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(K, M)).comp r) K,
      ∀ (t : unitInterval) (q : L × Ici (0 : ℝ)),
        H (t, e q) = (e (q.1, ⟨(1 - t.val) * q.2.val,
          mul_nonneg (sub_nonneg.mpr t.property.2) q.2.property⟩) : M) := by
  classical
  let shrink : unitInterval × (L × Ici (0 : ℝ)) → L × Ici (0 : ℝ) :=
    fun p => (p.2.1, ⟨(1 - p.1.val) * p.2.2.val,
      mul_nonneg (sub_nonneg.mpr p.1.property.2) p.2.2.property⟩)
  have hshrink : Continuous shrink := by
    exact continuous_snd.fst.prodMk
      (((continuous_const.sub continuous_fst.subtype_val).mul
        continuous_snd.snd.subtype_val).subtype_mk _)
  let exterior : unitInterval × ↥((interior K)ᶜ) → M :=
    fun p => (e (shrink (p.1, e.symm p.2)) : M)
  have hexterior : Continuous exterior :=
    continuous_subtype_val.comp (e.continuous.comp
      (hshrink.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))))
  have hfix (t : unitInterval) (x : ↥((interior K)ᶜ)) (hx : (x : M) ∈ K) :
      exterior (t, x) = x := by
    have hs : shrink (t, e.symm x) = e.symm x := by
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change (1 - t.val) * (e.symm x).2.val = (e.symm x).2.val
      rw [hzero x hx, mul_zero]
    change (e (shrink (t, e.symm x)) : M) = x
    rw [hs, e.apply_symm_apply]
  let H : unitInterval × M → M := fun p =>
    if hx : p.2 ∈ K then p.2
    else exterior (p.1, ⟨p.2, fun hi => hx (interior_subset hi)⟩)
  have hHK (t : unitInterval) (x : M) (hx : x ∈ K) : H (t, x) = x := by
    simp only [H, dite_eq_left hx]
  have hHE (t : unitInterval) (x : ↥((interior K)ᶜ)) :
      H (t, x.val) = exterior (t, x) := by
    by_cases hx : x.val ∈ K
    · rw [hHK t x.val hx, hfix t x hx]
    · simp only [H, dite_eq_right hx]
  have hH : Continuous H := by
    have hcore : ContinuousOn H (Prod.snd ⁻¹' K) := by
      apply continuous_snd.continuousOn.congr
      intro p hp
      exact hHK p.1 p.2 hp
    have hend : ContinuousOn H (Prod.snd ⁻¹' (interior K)ᶜ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let f : (Prod.snd ⁻¹' (interior K)ᶜ : Set (unitInterval × M)) →
          unitInterval × ↥((interior K)ᶜ) := fun p => (p.val.1, ⟨p.val.2, p.property⟩)
      have hf : Continuous f :=
        continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
      have heq : ((Prod.snd ⁻¹' (interior K)ᶜ).domRestrict H) = exterior ∘ f := by
        funext p
        exact hHE p.val.1 ⟨p.val.2, p.property⟩
      rw [heq]
      exact hexterior.comp hf
    have hcover : (Prod.snd ⁻¹' K : Set (unitInterval × M)) ∪
        (Prod.snd ⁻¹' (interior K)ᶜ) = univ := by
      ext p
      simp only [mem_union, mem_preimage, mem_compl_iff, mem_univ, iff_true]
      by_cases hp : p.2 ∈ K
      · exact Or.inl hp
      · exact Or.inr (fun hi => hp (interior_subset hi))
    rw [← continuousOn_univ, ← hcover]
    exact hcore.union_of_isClosed hend (hK.preimage continuous_snd)
      (isClosed_compl_iff.mpr isOpen_interior |>.preimage continuous_snd)
  have hstart (x : M) : H (0, x) = x := by
    by_cases hx : x ∈ K
    · exact hHK 0 x hx
    · let y : ↥((interior K)ᶜ) := ⟨x, fun hi => hx (interior_subset hi)⟩
      rw [hHE 0 y]
      have hs : shrink (0, e.symm y) = e.symm y := by
        apply Prod.ext
        · rfl
        apply Subtype.ext
        change (1 - (0 : ℝ)) * (e.symm y).2.val = (e.symm y).2.val
        ring
      change (e (shrink (0, e.symm y)) : M) = x
      rw [hs, e.apply_symm_apply]
  have hfinish (x : M) : H (1, x) ∈ K := by
    by_cases hx : x ∈ K
    · rwa [hHK 1 x hx]
    · let y : ↥((interior K)ᶜ) := ⟨x, fun hi => hx (interior_subset hi)⟩
      rw [hHE 1 y]
      have hs : shrink (1, e.symm y) = ((e.symm y).1, ⟨0, by simp⟩) := by
        apply Prod.ext
        · rfl
        apply Subtype.ext
        change (1 - (1 : ℝ)) * (e.symm y).2.val = 0
        ring
      change (e (shrink (1, e.symm y)) : M) ∈ K
      rw [hs]
      exact hboundary _
  let r : C(M, K) := ⟨fun x => ⟨H (1, x), hfinish x⟩,
    (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let F : HomotopyRel (ContinuousMap.id M)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(K, M)).comp r) K :=
    { toFun := H, continuous_toFun := hH,
      map_zero_left := hstart, map_one_left := fun _ => rfl,
      prop' := fun t x hx => hHK t x hx }
  refine ⟨r, F, ?_⟩
  intro t q
  change H (t, (e q).val) = _
  rw [hHE t (e q)]
  change (e (shrink (t, e.symm (e q))) : M) = _
  rw [e.symm_apply_apply]

/-- The homotopy equivalence produced by an exterior collar has the actual
inclusion of the core as its inverse. -/
theorem exists_homotopyEquiv_of_exterior_collar
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : L, (e (z, ⟨0, by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0) :
    ∃ F : M ≃ₕ K, ∀ x : K, F.symm x = (x : M) := by
  obtain ⟨r, H, _⟩ := exists_deformationRetraction_of_exterior_collar hK e hboundary hzero
  let i : C(K, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hri : r.comp i = ContinuousMap.id K := by
    ext x
    exact (H.eq_snd 0 x.property).symm.trans (H.apply_zero x.val)
  refine ⟨⟨r, i, ⟨H.toHomotopy.symm⟩, ?_⟩, fun _ => rfl⟩
  rw [hri]

end IndexTheory
