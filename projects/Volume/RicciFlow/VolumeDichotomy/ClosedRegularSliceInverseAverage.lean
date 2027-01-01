/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceTubularNeighborhood
import Mathlib.Topology.MetricSpace.Thickening

/-! # Gluing inverse charts over a compact part of a regular time slice

One fixed embedding and retraction work for every source row. The
admissible error is uniform over the compact set and is chosen before
the source charts, their number, their partition, or the row.
-/
noncomputable section
open Set Function TopologicalSpace Metric Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Compact target data for averaging inverse comparisons. Including the
center explicitly allows the compact set to be empty or disconnected. -/
theorem closedRegularSlice_exists_uniform_retraction (x : M) (K : Set M) (hK : IsCompact K) :
    ∃ (U : Opens M) (n : ℕ) (e : U → EuclideanSpace ℝ (Fin n))
      (r : EuclideanSpace ℝ (Fin n) → U) (V : Opens (EuclideanSpace ℝ (Fin n))) (δ : ℝ),
      insert x K ⊆ U ∧ ContMDiff (𝓡 d) (𝓡 n) ∞ e ∧ _root_.Topology.IsEmbedding e ∧
      (∀ p, Injective (mfderiv (𝓡 d) (𝓡 n) e p)) ∧ ContMDiffOn (𝓡 n) (𝓡 d) ∞ r V ∧
      (∀ p, r (e p) = p) ∧ 0 < δ ∧
      ∀ p : U, p.val ∈ insert x K → closedBall (e p) δ ⊆ V := by
  classical
  obtain ⟨U, n, e, q, L, T, hU, _, inside, he, emb, hi, tube, hq, fixed⟩ :=
    closedRegularSlice_exists_compact_smooth_retraction (d := d) (insert x K) (hK.insert x)
      (insert_nonempty x K)
  let C := (Subtype.val : U → M) ⁻¹' insert x K
  have hC : IsCompact C := _root_.Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (hK.insert x) (fun z hz => ⟨⟨z, hU hz⟩, rfl⟩)
  let : Nonempty U := ⟨⟨x, hU (mem_insert x K)⟩⟩
  obtain ⟨O, ho, pre⟩ := emb.isInducing.isOpen_iff.mp (isOpen_interior (s := L))
  let V : Set (EuclideanSpace ℝ (Fin n)) := (T : Set _) ∩ O
  let r (z : EuclideanSpace ℝ (Fin n)) := if z ∈ O then q z else invFun e z
  have hV : IsOpen V := T.isOpen.inter ho
  have hcore : e '' C ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨tube (mem_image_of_mem e (inside hp)), show p ∈ e ⁻¹' O from pre.symm ▸ inside hp⟩
  have hr : ContMDiffOn (𝓡 n) (𝓡 d) ∞ r V :=
    (hq.mono inter_subset_left).congr (fun z hz => ite_eq_left hz.2)
  have hleft (p : U) : r (e p) = p := by
    by_cases hit : e p ∈ O
    · exact (ite_eq_left hit).trans (fixed p (interior_subset (pre ▸ (show p ∈ e ⁻¹' O from hit))))
    · exact (ite_eq_right hit).trans (leftInverse_invFun emb.injective p)
  obtain ⟨δ, hδ, htube⟩ := (hC.image he.continuous).exists_cthickening_subset_open hV hcore
  exact ⟨U, n, e, r, ⟨V, hV⟩, δ, hU, he, emb, hi, hr, hleft, hδ, fun p hp =>
    (closedBall_subset_cthickening (mem_image_of_mem e (show p ∈ C from hp)) δ).trans htube⟩

section InverseCharts
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A partition of unity glues local inverse charts by taking their
ambient weighted average and retracting. Only charts with nonzero
weight at a point must be close to the common compact core there. -/
theorem closedRegularSlice_inverse_chart_average {ι : Type*} {U : Opens M}
    {e : U → F} (he : ContMDiff (𝓡 d) 𝓘(ℝ, F) ∞ e) (r : F → U) (V : Opens F)
    (hr : ContMDiffOn 𝓘(ℝ, F) (𝓡 d) ∞ r V) {s : Set X} (a : SmoothPartitionOfUnity ι I X s)
    (u : ι → X → U) (W : ι → Opens X) (ha : a.IsSubordinate (fun i => (W i : Set X)))
    (hu : ∀ i, ContMDiffOn I (𝓡 d) ∞ (u i) (W i)) (C : Set U) {δ : ℝ}
    (hball : ∀ p ∈ C, closedBall (e p) δ ⊆ V)
    (hclose : ∀ z ∈ s, ∃ p ∈ C, ∀ i, a i z ≠ 0 → e (u i z) ∈ closedBall (e p) δ) :
    let b (z : X) := ∑ᶠ i, a i z • e (u i z)
    MapsTo b s V ∧ ContMDiffOn I (𝓡 d) ∞ (r ∘ b) s := by
  intro b
  have hmap : MapsTo b s V := by
    intro z hz
    obtain ⟨p, hp, near⟩ := hclose z hz
    exact hball p hp (a.finsum_smul_mem_convex (g := fun i x => e (u i x))
      hz near (convex_closedBall (e p) δ))
  have smooth : ContMDiff I 𝓘(ℝ, F) ∞ b :=
    ha.contMDiff_finsum_smul (fun i => (W i).isOpen) (fun i => he.comp_contMDiffOn (hu i))
  exact ⟨hmap, hr.comp smooth.contMDiffOn hmap⟩

end InverseCharts
end RicciFlow.VolumeDichotomy
