/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow

/-! # Separable ambients for a sequence converging on compact windows

We use the union of the embedded slices as in Bennett Chow's
`CorrespondenceCountableModel`, commit `f563ae1b12`. Keeping that union
with its subspace metric works even when the given ambients are incomplete.
-/
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- A sequence and its limit may be compared in separable ambients, with
the same embedding times and with convergence on the same compact windows. -/
theorem ConvergesWithinOnCompacts.exists_separable
    {I : Option ℕ → Set ℝ} {P : ∀ i, MetricFlowPair.{u} (I i)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) :
    ∃ D : Correspondence.{u, v} (fun o => (P o).flow) A, (∀ i, D.times i = C.times i) ∧
      (∀ t, SeparableSpace (D.Space t)) ∧ ConvergesWithinOnCompacts P D J := by
  classical
  let img (i : Option ℕ) (t : A) := if ht : (t : ℝ) ∈ C.times i then
    range (C.embedding i ⟨t, ht⟩) else ∅
  have hsep (i : Option ℕ) (t : A) : IsSeparable (img i t) := by
    dsimp only [img]
    split
    · exact isSeparable_range (C.continuous_embedding i _)
    · exact countable_empty.isSeparable
  let S (t : A) := ⋃ i, img i t
  have hs (t : A) : IsSeparable (S t) := IsSeparable.iUnion fun i => hsep i t
  let emb (i : Option ℕ) (t : C.times i) (x : (P i).flow.Slice ⟨t, C.subset_domain i t.2⟩) :
      S ⟨t, C.subset_ambient i t.2⟩ := by
    refine ⟨C.embedding i t x, mem_iUnion.mpr ⟨i, ?_⟩⟩
    simp only [img, dite_eq_left t.2]
    exact mem_range_self x
  let D : Correspondence.{u, v} (fun o => (P o).flow) A :=
    ⟨fun t => S t, inferInstance, C.times, C.subset_domain, C.subset_ambient, emb,
      fun i t x y => C.isometry_embedding i t x y⟩
  let e : AmbientEmbedding D C := {
    times_subset := fun _ => Subset.rfl
    map := fun _ x => x.val
    isometry_map := fun _ => isometry_subtype_coe
    map_embedding := fun _ _ _ => rfl }
  refine ⟨D, fun _ => rfl, fun t => (hs t).separableSpace, ?_⟩
  apply (convergesWithinOnCompacts_iff ..).mpr
  intro a b hab
  obtain ⟨hn, hdom, hlim⟩ := (convergesWithinOnCompacts_iff ..).mp h a b hab
  refine ⟨hn, hdom, hlim.congr fun n => ?_⟩
  exact (e.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin_eq
    (fun _ => Subset.rfl)

end Bamler.MetricFlowPair
