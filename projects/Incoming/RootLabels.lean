/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import RootColors

/-! # Labeling near a fixed simple fiber

Select a nearest root for each root at the center. The selections are
continuous at the center, hence pairwise distinct near the center. Counting
roots shows that these selections exhaust the neighboring fibers.
-/

open Set Filter Polynomial
open scoped Topology

namespace MMPCheck

variable {d : ℕ}
    (q : Polynomial (MvPolynomial (Fin d) ℂ)) (hm : q.Monic) (hr : 0 < q.natDegree)
    (D : MvPolynomial (Fin d) ℂ)
    (hs : ∀ y ∈ normalizationOpen D, (atBase q y).Separable)

private theorem injective_near_finite {Y : Type*} [TopologicalSpace Y] (x : Y)
    (T : Finset ℂ) (w : ℂ → Y → ℂ)
    (hw : ∀ z ∈ T, w z x = z ∧ ContinuousAt (w z) x) :
    ∀ᶠ y in 𝓝 x, Set.InjOn (fun z => w z y) (T : Set ℂ) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ T, ∀ a ∈ T, z ≠ a → w z y ≠ w a y := by
    apply (eventually_all_finset T).mpr
    intro z hz
    apply (eventually_all_finset T).mpr
    intro a ha
    by_cases e : z = a
    · exact Eventually.of_forall fun _ hne => (hne e).elim
    have ne : w z x ≠ w a x := by rwa [(hw z hz).1, (hw a ha).1]
    exact (((hw z hz).2.ne_iff_eventually_ne (hw a ha).2).mp ne).mono fun _ hne _ => hne
  filter_upwards [h] with y hy
  exact fun z hz a ha he => not_not.mp fun hne => hy z hz a ha hne he

include hm hs in
private theorem number_of_roots (x : Fin d → ℂ) (hx : x ∈ normalizationOpen D) :
    (atBase q x).roots.toFinset.card = q.natDegree := by
  have split : (atBase q x).Splits := IsAlgClosed.splits _
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (hs x hx)), ← split.natDegree_eq_card_roots]
  exact hm.natDegree_map (MvPolynomial.eval x)

include hm hr hs in
/-- A fixed finite set of labels represents the selected factor throughout
a neighborhood of a good parameter. -/
theorem local_selected_factor (u v : Set ((Fin d → ℂ) × ℂ)) (hu : IsOpen u) (hv : IsOpen v)
    (cov : rootLocus q D ⊆ u ∪ v)
    (disj : ¬(rootLocus q D ∩ (u ∩ v)).Nonempty)
    (x : Fin d → ℂ) (hx : x ∈ normalizationOpen D) :
    ∃ (A : Finset ℂ) (w : ℂ → (Fin d → ℂ) → ℂ),
      (∀ z ∈ A, (∀ y, (atBase q y).IsRoot (w z y)) ∧ ContinuousAt (w z) x) ∧
      ∀ᶠ y in 𝓝 x, selectedFactor q u y = ∏ z ∈ A, (X - C (w z y)) := by
  classical
  let T := (atBase q x).roots.toFinset
  have select (z : ℂ) : ∃ w : (Fin d → ℂ) → ℂ, z ∈ T →
      (∀ y, (atBase q y).IsRoot (w y)) ∧ w x = z ∧ ContinuousAt w x := by
    by_cases hz : z ∈ T
    · obtain ⟨w, hw⟩ := select_root q hm hr x z (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))
      exact ⟨w, fun _ => hw⟩
    exact ⟨fun _ => 0, fun h => (hz h).elim⟩
  choose w hw using select
  have hgood : ∀ᶠ y in 𝓝 x, y ∈ normalizationOpen D := by
    have ho : IsOpen (normalizationOpen D) :=
      isOpen_ne_fun (MvPolynomial.continuous_eval D) continuous_const
    exact ho.mem_nhds hx
  have color : ∀ᶠ y in 𝓝 x, ∀ z ∈ T, (y, w z y) ∈ u ↔ (x, z) ∈ u := by
    apply (eventually_all_finset T).mpr
    intro z hz
    obtain ⟨root, eq, ct⟩ := hw z hz
    have t : Tendsto (fun y => (y, w z y)) (𝓝 x) (𝓝 (x, z)) := by
      have te := ct.tendsto
      rw [eq] at te
      exact tendsto_id.prodMk_nhds te
    by_cases h : (x, z) ∈ u
    · filter_upwards [t (hu.mem_nhds h)] with y hy
      exact iff_of_true hy h
    have mv : (x, z) ∈ v := Or.resolve_left
      (cov (show (x, z) ∈ rootLocus q D from
        ⟨hx, isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)⟩)) h
    filter_upwards [hgood, t (hv.mem_nhds mv)] with y hy hy'
    exact iff_of_false (fun he => disj ⟨(y, w z y), ⟨hy, root y⟩, he, hy'⟩) h
  refine ⟨T.filter (fun z => (x, z) ∈ u), w, ?_, ?_⟩
  · intro z hz
    obtain ⟨root, _, c⟩ := hw z (Finset.mem_filter.mp hz).1
    exact ⟨root, c⟩
  have inj := injective_near_finite x T w fun z hz => (hw z hz).2
  filter_upwards [hgood, color, inj] with y hy hc hi
  have image : T.image (fun z => w z y) = (atBase q y).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
      apply Multiset.mem_toFinset.mpr
      exact (mem_roots (hm.map (MvPolynomial.eval y)).ne_zero).mpr ((hw z hz).1 y)
    rw [Finset.card_image_of_injOn hi, number_of_roots q hm D hs y hy]
    exact (number_of_roots q hm D hs x hx).ge
  have keep : T.filter (fun z => (y, w z y) ∈ u) = T.filter (fun z => (x, z) ∈ u) :=
    Finset.filter_congr hc
  rw [selectedFactor, ← image, Finset.filter_image, keep]
  exact Finset.prod_image (hi.mono (Finset.filter_subset _ _))

end MMPCheck
