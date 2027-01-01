import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Compactness.Compact

/-!
# Metric spaces and topology

Companion to the opening lesson in Foundations of Riemannian Geometry.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e, Lean 4.35.0-rc3.
Use "Go to Definition" on the names in the #check commands.
-/

open Filter Set Topology

namespace MetricTopologyLesson

universe u

#check MetricSpace
#check PseudoMetricSpace
#check dist_nonneg
#check dist_eq_zero
#check dist_comm
#check dist_triangle

#check TopologicalSpace
#check isOpen_empty
#check isOpen_univ
#check IsOpen.inter
#check isOpen_sUnion

section
variable {X : Type u} [MetricSpace X]

#synth TopologicalSpace X
#check Metric.ball
#check Metric.isOpen_ball

theorem open_iff_balls (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U :=
  Metric.isOpen_iff

end

#check CompactSpace
#check IsCompact

theorem compact_iff_open_covers (X : Type u) [TopologicalSpace X] :
    CompactSpace X ↔
      ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
        univ ⊆ ⋃ i, U i →
        ∃ s : Finset ι, univ ⊆ ⋃ i ∈ s, U i :=
  isCompact_univ_iff.symm.trans isCompact_iff_finite_subcover

#check T2Space
#check t2_separation

section
variable (X : Type u) [MetricSpace X]

-- The library instance and the direct proof with two balls.
#synth T2Space X

theorem hausdorff_of_metric : T2Space X := by
  constructor
  intro x y hxy
  let r := dist x y / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hxy)
  have hsum : r + r ≤ dist x y := (add_halves (dist x y)).le
  exact ⟨Metric.ball x r, Metric.ball y r,
    Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.mem_ball_self hr, Metric.mem_ball_self hr,
    Metric.ball_disjoint_ball hsum⟩

#check CompleteSpace
#check CauchySeq
#check Metric.cauchySeq_iff
#check Metric.tendsto_atTop

theorem complete_iff_sequences :
    CompleteSpace X ↔
      ∀ u : ℕ → X, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x) := by
  constructor
  · intro h u hu
    exact cauchySeq_tendsto_of_complete hu
  · exact Metric.complete_of_cauchySeq_tendsto

end

end MetricTopologyLesson
