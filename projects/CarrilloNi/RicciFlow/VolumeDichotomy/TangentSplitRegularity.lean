/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentMetricRegularity

/-! # Intrinsic regularity under the product isometry of a tangent slice -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- Countable spatial Minkowski covers of the intrinsic singular set live on
the original slice. A product isometry transported from a measured limit is
sufficient to exclude every singular point. -/
theorem metricRegular_everywhere_of_split_isometry
    {X Y : Type u} [MetricSpace X] [MetricSpace Y] (n : ℕ)
    (e : X ≃ᵢ WithLp 2 (Y × ℝ)) (A : ℕ → Set X)
    (hex : {x | ¬ IsMetricRegularPoint n x} ⊆ ⋃ k, A k)
    (hc : ∀ k, ∃ C d : ℝ, d < 1 ∧ ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ ∃ Z : ℕ → Finset X,
        (∀ j, A k ⊆ ⋃ z ∈ Z j, closedBall z (r j)) ∧
          ∀ j, ((Z j).card : ℝ) ≤ C * (r j) ^ (-d)) :
    ∀ x : X, IsMetricRegularPoint n x := by
  have hs : {z | ¬ IsMetricRegularPoint n z} ⊆ ⋃ k, e '' A k := by
    intro z hz
    have hbad : ¬ IsMetricRegularPoint n (e.symm z) := fun h =>
      hz (by simpa using h.map e)
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hex hbad)
    exact mem_iUnion.mpr ⟨k, e.symm z, hk, e.apply_symm_apply z⟩
  apply fun x => (metricRegularPoint_isometry_iff n e x).mp
    (metricRegular_everywhere_of_product_covers n (fun k => e '' A k) hs ?_ (e x))
  intro k
  obtain ⟨C,d,hd,r,hr,hl,Z,hz,hcount⟩ := hc k
  refine ⟨C,d,hd,r,hr,hl,fun j => (Z j).map e.toEquiv.toEmbedding,?_,?_⟩
  · rintro j _ ⟨x,hx,rfl⟩
    obtain ⟨c,hc,hb⟩ := mem_iUnion₂.mp (hz j hx)
    refine mem_iUnion₂.mpr ⟨e c, Finset.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
    exact (e.dist_eq x c).trans_le hb
  · simpa only [Finset.card_map] using hcount

end RicciFlow.VolumeDichotomy
