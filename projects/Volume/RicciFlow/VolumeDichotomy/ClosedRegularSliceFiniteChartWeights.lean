/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Finite compactly supported weights for the given inverse charts

Choose these functions on the regular slice once, before choosing a
closed row. Their supports lie strictly inside the prescribed chart
domains. Their sum is one throughout a neighborhood of the compact set.
-/
noncomputable section
open Set Filter Function TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A finite family of fixed target weights subordinate to a given cover.
Its compact supports can be transported separately through the prescribed
row embeddings. The same weights add up to one on an open set around K. -/
theorem closedRegularSlice_finite_chart_weights {j : Type*} (W : j → Opens M)
    (K : Set M) (hK : IsCompact K) (cover : ∀ p ∈ K, ∃ i, p ∈ W i) :
    ∃ (U : Opens M) (ι : Type u) (_ : Finite ι) (index : ι → j)
      (w : ι → M → ℝ), K ⊆ U ∧
      (∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (w i) ∧ HasCompactSupport (w i) ∧
        tsupport (w i) ⊆ W (index i) ∧ ∀ p, w i p ∈ Icc 0 1) ∧
      ∀ p ∈ U, ∑ᶠ i, w i p = 1 := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) M
  obtain ⟨L, hL, hKU, hLW⟩ := exists_compact_between hK (isOpen_iUnion (fun i => (W i).isOpen))
    (fun p hp => mem_iUnion.mpr (cover p hp))
  let idx (p : L) := (mem_iUnion.mp (hLW p.property)).choose
  have picked (p : L) : p.val ∈ W (idx p) := (mem_iUnion.mp (hLW p.property)).choose_spec
  let V (p : M) : Set M := if h : p ∈ L then W (idx ⟨p, h⟩) else univ
  have nbhd (p : M) (hp : p ∈ L) : V p ∈ 𝓝 p := by
    simpa only [V, dite_eq_left hp] using (W (idx ⟨p, hp⟩)).isOpen.mem_nhds (picked ⟨p, hp⟩)
  obtain ⟨ι, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 d) hL.isClosed nbhd
  have fs := b.locallyFinite.finite_nonempty_inter_compact hL
  have hf : Finite ι := Finite.of_finite_univ (fs.subset (fun i _ =>
    ⟨b.c i, (b i).c_mem_support, b.c_mem' i⟩))
  let w := b.toSmoothPartitionOfUnity
  refine ⟨⟨interior L, isOpen_interior⟩, ι, hf, fun i => idx ⟨b.c i, b.c_mem' i⟩,
    fun i => w i, hKU, ?_, fun p hp => w.sum_eq_one (interior_subset hp)⟩
  intro i
  have incl := b.support_toSmoothPartitionOfUnity_subset i
  have sub := hb.toSmoothPartitionOfUnity i
  exact ⟨(w i).contMDiff, (b i).hasCompactSupport.of_isClosed_subset isClosed_closure
    (closure_mono incl), by simpa only [V, dite_eq_left (b.c_mem' i)] using sub,
    fun p => ⟨w.nonneg i p, w.le_one i p⟩⟩

end RicciFlow.VolumeDichotomy
