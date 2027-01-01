/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Uniform convergence on a dense set controls the continuous extensions -/

open Filter Set
open scoped Topology

variable {X Y : Type*} [TopologicalSpace Y] {ι : X → Y}
  {v : ℕ → Y → ℝ} {f : X → ℝ}

/-- A uniform Cauchy estimate on a dense set propagates to the whole
space. Allow slack to use a closed inequality in the density argument. -/
theorem DenseRange.uniform_cauchy_of_restriction (h : DenseRange ι)
    (cv : ∀ n, Continuous (v n))
    (lim : TendstoUniformly (fun n => v n ∘ ι) f atTop) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ y, dist (v i y) (v j y) ≤ ε := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp lim (ε / 2) (half_pos he))
  refine ⟨N, fun i hi j hj y => h.induction_on y ?_ ?_⟩
  · exact isClosed_le ((cv i).dist (cv j)) continuous_const
  · intro x
    refine (dist_triangle_left _ _ (f x)).trans ?_
    simpa only [Function.comp_apply, add_halves] using (add_lt_add (hn i hi x) (hn j hj x)).le

/-- Recover a continuous extension of the limit. The ambient space
need not be compact. -/
theorem DenseRange.exists_uniform_extension (h : DenseRange ι) (cv : ∀ n, Continuous (v n))
    (lim : TendstoUniformly (fun n => v n ∘ ι) f atTop) :
    ∃ g : Y → ℝ, Continuous g ∧ f = g ∘ ι ∧ TendstoUniformly v g atTop := by
  have cauchy (y : Y) : CauchySeq (fun n => v n y) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N, hn⟩ := h.uniform_cauchy_of_restriction cv lim (half_pos he)
    exact ⟨N, fun i hi j hj => (hn i hi j hj y).trans_lt (half_lt_self he)⟩
  choose g point using fun y => cauchySeq_tendsto_of_complete (cauchy y)
  have unif : TendstoUniformly v g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    obtain ⟨N, hn⟩ := h.uniform_cauchy_of_restriction cv lim (half_pos he)
    filter_upwards [eventually_ge_atTop N] with j hj y
    refine lt_of_le_of_lt ?_ (half_lt_self he)
    exact le_of_tendsto ((point y).dist tendsto_const_nhds)
      ((eventually_ge_atTop N).mono fun i hi => hn i hi j hj y)
  exact ⟨g, unif.continuous (Eventually.of_forall cv).frequently,
    funext fun x => tendsto_nhds_unique (lim.tendsto_at x) (point (ι x)), unif⟩
