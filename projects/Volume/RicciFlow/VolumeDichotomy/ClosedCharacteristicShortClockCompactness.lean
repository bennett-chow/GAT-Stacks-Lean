/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Joint compactness from actual short clock transport and compact slices

This isolates the remaining geometric producers: compact containers on the
fixed slices and actual short transport from those slices. Neither a joint
compactness assumption nor radius convergence replaces them.
-/
noncomputable section
open Set Filter Topology
namespace RicciFlow.VolumeDichotomy
variable {M : Type*} [TopologicalSpace M]

/-- Joint continuity on an actual open partial-transport domain gives a
uniform compact tube around a compact set of initial points. -/
theorem exists_compact_partial_transport_tube
    (D : Set (ℝ × M)) (openD : IsOpen D) (Φ : ℝ × M → M)
    (continuous : ContinuousOn Φ D) (K : Set M) (compact : IsCompact K)
    (zero : ∀ x ∈ K, (0, x) ∈ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : Set M, IsCompact C ∧
      ∀ s x, |s| ≤ ε → x ∈ K → (s, x) ∈ D ∧ Φ (s, x) ∈ C := by
  have initial : ({0} : Set ℝ) ×ˢ K ⊆ D := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rcases mem_singleton_iff.mp hs with rfl
    exact zero x hx
  obtain ⟨U, V, openU, _, containsZero, containsK, product⟩ :=
    generalized_tube_lemma isCompact_singleton compact openD initial
  obtain ⟨r, positive, ball⟩ := Metric.mem_nhds_iff.mp
    (openU.mem_nhds (containsZero (mem_singleton 0)))
  let ε := r / 2
  have positiveε : 0 < ε := half_pos positive
  have domain : Icc (-ε) ε ×ˢ K ⊆ D := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    apply product
    refine ⟨ball ?_, containsK hx⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hs).trans_lt (half_lt_self positive)
  let C := Φ '' (Icc (-ε) ε ×ˢ K)
  have compactC : IsCompact C :=
    (isCompact_Icc.prod compact).image_of_continuousOn (continuous.mono domain)
  refine ⟨ε, positiveε, C, compactC, ?_⟩
  intro s x hs hx
  exact ⟨domain ⟨abs_le.mp hs, hx⟩, ⟨(s, x), ⟨abs_le.mp hs, hx⟩, rfl⟩⟩

variable [T2Space M]

/-- A compact physical time band and actual short clock transport from
compact slice containers imply joint relative compactness. Slice containers
may depend on the target time; the finite subcover supplies a single joint
compact container. No common per-point cost or completeness is used. -/
theorem isCompact_closure_of_short_clock_transport
    (D : Set (ℝ × M)) (openD : IsOpen D) (Φ : ℝ × M → M)
    (continuous : ContinuousOn Φ D) (zero : ∀ x : M, (0, x) ∈ D)
    (clock : M → ℝ) (S : Set M) (B : Set ℝ) (compactBand : IsCompact B)
    (times : ∀ z ∈ S, clock z ∈ B)
    (short : ∀ t ∈ B, ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set M, IsCompact K ∧
      ∀ z ∈ S, |clock z - t| < δ →
        ∃ y ∈ K, (clock z - t, y) ∈ D ∧ Φ (clock z - t, y) = z) :
    IsCompact (closure S) := by
  classical
  choose δ positiveδ K compactK represent using (fun t : B => short t.val t.2)
  choose ε positiveε C compactC tube using (fun t : B =>
    exists_compact_partial_transport_tube D openD Φ continuous (K t) (compactK t)
      (fun x _ => zero x))
  let radius (t : B) := min (δ t) (ε t)
  have positive (t : B) : 0 < radius t := lt_min (positiveδ t) (positiveε t)
  let U (t : B) := Ioo ((t : ℝ) - radius t) ((t : ℝ) + radius t)
  have cover : B ⊆ ⋃ t : B, U t := by
    intro t ht
    apply mem_iUnion.mpr
    refine ⟨⟨t, ht⟩, ?_⟩
    constructor <;> linarith [positive ⟨t, ht⟩]
  obtain ⟨F, finiteCover⟩ := compactBand.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
  have container : S ⊆ ⋃ t ∈ F, C t := by
    intro z hz
    obtain ⟨t, ht⟩ := mem_iUnion.mp (finiteCover (times z hz))
    obtain ⟨member, window⟩ := mem_iUnion.mp ht
    have close : |clock z - (t : ℝ)| < radius t := abs_lt.mpr
      ⟨by linarith [window.1], by linarith [window.2]⟩
    obtain ⟨y, hy, _, equal⟩ := represent t z hz (close.trans_le (min_le_left _ _))
    have inside := (tube t (clock z - t) y (close.le.trans (min_le_right _ _)) hy).2
    rw [equal] at inside
    exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨member, inside⟩⟩
  have compactContainer : IsCompact (⋃ t ∈ F, C t) :=
    F.isCompact_biUnion (fun t _ => compactC t)
  exact compactContainer.of_isClosed_subset isClosed_closure
    (closure_minimal container compactContainer.isClosed)

end RicciFlow.VolumeDichotomy
