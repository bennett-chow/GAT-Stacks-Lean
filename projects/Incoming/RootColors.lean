/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import SimpleRootLocus

/-! # The factors selected by two open colors

For positive degree at a common parameter, openness of projection suffices.
No global choice of root labels or constant-degree argument is required.
-/

noncomputable section

open Set Filter Polynomial
open scoped Topology

namespace MMPCheck

variable {d : ℕ}
    (q : Polynomial (MvPolynomial (Fin d) ℂ)) (hm : q.Monic) (hr : 0 < q.natDegree)
    (D : MvPolynomial (Fin d) ℂ)
    (u v : Set ((Fin d → ℂ) × ℂ))

def rootProjection : Set (Fin d → ℂ) :=
  {x | ∃ z, (atBase q x).IsRoot z ∧ (x, z) ∈ u}

include hm hr in
/-- The nearest-root selection is continuous at the single chosen
parameter. The polynomial is permitted to have multiple roots. -/
theorem select_root (x : Fin d → ℂ) (z : ℂ) (hz : (atBase q x).IsRoot z) :
    ∃ w : (Fin d → ℂ) → ℂ, (∀ y, (atBase q y).IsRoot (w y)) ∧
      w x = z ∧ ContinuousAt w x := by
  have ht : Tendsto (fun y => (atBase q y).eval z) (𝓝 x) (𝓝 0) := by
    rw [← IsRoot.def.mp hz]
    exact (continuous_atBase_eval q z).continuousAt
  obtain ⟨w, hw, lim⟩ := roots_tendsto_of_eval (atBase q) hr
    (fun y => hm.map (MvPolynomial.eval y)) (fun y => hm.natDegree_map (MvPolynomial.eval y)) z ht
  have e := eq_of_tendsto_nhds lim
  exact ⟨w, hw, e, show Tendsto w (𝓝 x) (𝓝 (w x)) by rwa [e]⟩

include hm hr in
theorem root_projection_open (hu : IsOpen u) : IsOpen (rootProjection q u) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨z, hz, hu'⟩
  obtain ⟨w, hw, e, h⟩ := select_root q hm hr x z hz
  have t : ContinuousAt (fun y => (y, w y)) x := continuousAt_id.prodMk h
  have hmem : (x, w x) ∈ u := by rwa [e]
  filter_upwards [t.preimage_mem_nhds (hu.mem_nhds hmem)] with y hy
  exact ⟨w y, hw y, hy⟩

include hm hr in
/-- Both colors occur in the same fiber. -/
theorem common_parameter (hu : IsOpen u) (hv : IsOpen v)
    (cov : rootLocus q D ⊆ u ∪ v)
    (mu : (rootLocus q D ∩ u).Nonempty) (mv : (rootLocus q D ∩ v).Nonempty) :
    (normalizationOpen D ∩ (rootProjection q u ∩ rootProjection q v)).Nonempty := by
  have cover : normalizationOpen D ⊆ rootProjection q u ∪ rootProjection q v := by
    intro x hx
    have hd : 0 < (atBase q x).natDegree := by
      rw [atBase, hm.natDegree_map]
      exact hr
    obtain ⟨z, hz, _⟩ := root_power_le_eval _ (hm.map (MvPolynomial.eval x)) hd 0
    rcases cov (show (x, z) ∈ rootLocus q D from ⟨hx, hz⟩) with h | h
    · exact Or.inl ⟨z, hz, h⟩
    · exact Or.inr ⟨z, hz, h⟩
  have hit (s : Set ((Fin d → ℂ) × ℂ)) (hs : (rootLocus q D ∩ s).Nonempty) :
      (normalizationOpen D ∩ rootProjection q s).Nonempty := by
    obtain ⟨⟨x, z⟩, ⟨hx, hz⟩, h⟩ := hs
    exact ⟨x, hx, z, hz, h⟩
  exact normalizationOpen_preconnected D _ _ (root_projection_open q hm hr u hu)
    (root_projection_open q hm hr v hv) cover (hit u mu) (hit v mv)

open Classical in
/-- The product is defined at every parameter. Its intended use is
over the principal open where the roots are distinct. -/
def selectedFactor (x : Fin d → ℂ) : ℂ[X] :=
  ∏ z ∈ (atBase q x).roots.toFinset with (x, z) ∈ u, (X - C z)

theorem selected_monic (x : Fin d → ℂ) : (selectedFactor q u x).Monic :=
  monic_prod_X_sub_C id _

include hm in
theorem selected_degree_pos (x : Fin d → ℂ) (h : x ∈ rootProjection q u) :
    0 < (selectedFactor q u x).natDegree := by
  classical
  obtain ⟨z, hz, hu⟩ := h
  let T := (atBase q x).roots.toFinset.filter fun w => (x, w) ∈ u
  have hzT : z ∈ T :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((mem_roots (hm.map (MvPolynomial.eval x)).ne_zero).mpr hz), hu⟩
  have hs : (selectedFactor q u x).Splits := IsAlgClosed.splits _
  rw [hs.natDegree_eq_card_roots, selectedFactor, roots_prod_X_sub_C]
  exact Finset.card_pos.mpr ⟨z, hzT⟩

include hm in
theorem selected_product (cov : rootLocus q D ⊆ u ∪ v)
    (disj : ¬(rootLocus q D ∩ (u ∩ v)).Nonempty) (x : Fin d → ℂ)
    (hx : x ∈ normalizationOpen D) (sep : (atBase q x).Separable) :
    atBase q x = selectedFactor q u x * selectedFactor q v x := by
  classical
  let T := (atBase q x).roots.toFinset
  have hc (z : ℂ) (hz : z ∈ T) : (x, z) ∈ v ↔ (x, z) ∉ u := by
    have h : (x, z) ∈ rootLocus q D :=
      ⟨hx, isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)⟩
    exact ⟨fun hv hu => disj ⟨(x, z), h, hu, hv⟩, fun h' => Or.resolve_left (cov h) h'⟩
  have e : T.filter (fun z => (x, z) ∈ v) = T.filter (fun z => (x, z) ∉ u) :=
    Finset.filter_congr hc
  change atBase q x = (∏ z ∈ T with (x, z) ∈ u, (X - C z)) *
    ∏ z ∈ T with (x, z) ∈ v, (X - C z)
  rw [e, Finset.prod_filter_mul_prod_filter_not]
  have hs : (atBase q x).Splits := IsAlgClosed.splits _
  unfold T
  rw [← Multiset.toFinset_eq (nodup_roots sep)]
  exact hs.eq_prod_roots_of_monic (hm.map (MvPolynomial.eval x))

end MMPCheck

end
