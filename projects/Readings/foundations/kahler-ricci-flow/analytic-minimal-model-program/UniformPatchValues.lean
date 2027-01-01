/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LocalSmoothBound
import Mathlib.MeasureTheory.Measure.Count

/-! # Uniform convergence on charts outside the countable cover

Every chart sees the same pointwise limit. Compactness upgrades this
to uniform convergence. To feed the earlier convergence-in-measure
criterion we may now use any measure, even counting measure.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Real

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set E} {w : ℕ → E → F} {g : E → F}

/-- A pointwise limit on the closed patch is also the uniform
limit there under the first bounds. -/
theorem HasFirstBounds.uniform [FiniteDimensional ℝ F] (h : HasFirstBounds K w)
    (hk : IsCompact K) (conv : Convex ℝ K)
    (lim : ∀ z ∈ K, Tendsto (fun j => w j z) atTop (𝓝 (g z))) :
    TendstoUniformlyOn w g atTop K := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  refine (UniformFun.tendsto_iff_tendstoUniformly
    (F := fun j => UniformFun.ofFun (fun x : K => w j x))
    (f := UniformFun.ofFun (fun x : K => g x))).mp (tendsto_of_subseq_tendsto fun n hn => ?_)
  obtain ⟨m, u, sm, _, hu⟩ := (h.reindex (S := K) Subset.rfl n).extract hk conv
  have eq : (fun x : K => u x) = fun x : K => g x := by
    funext x
    exact tendsto_nhds_unique (hu.tendsto_at x.property)
      ((lim x x.property).comp (hn.comp sm.tendsto_atTop))
  refine ⟨m, UniformFun.tendsto_iff_tendstoUniformly.mpr ?_⟩
  change TendstoUniformly (fun j (x : K) => w (n (m j)) x) (fun x => g x) atTop
  rw [← eq]
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hu

end

variable {E F : Type} [NormedAddCommGroup F] {K : Set E} {w : ℕ → E → F} {g : E → F}

/-- For a fixed positive threshold the exceptional sets are eventually
empty. No finite mass condition is needed. -/
theorem patch_measure_of_uniform [MeasurableSpace E] (h : TendstoUniformlyOn w g atTop K)
    (μ : Measure K) :
    TendstoInMeasure μ (fun j (z : K) => w j z) atTop (fun z => g z) := by
  refine tendstoInMeasure_iff_norm.mpr fun ε hε => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with j hj
  have e : {z : K | ε ≤ ‖w j z - g z‖} = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have t := hj z z.property
    rw [dist_comm, dist_eq_norm] at t
    exact (not_le.mpr t) hz
  change 0 = μ {z : K | ε ≤ ‖w j z - g z‖}
  rw [e, measure_empty]

/-- The measure here witnesses convergence of values only. It
has no role in the equation or in the averaging tests. -/
theorem patch_full_support [TopologicalSpace E] [MeasurableSpace E]
    (h : TendstoUniformlyOn w g atTop K) :
    ∃ μ : Measure K, μ.IsOpenPosMeasure ∧
      TendstoInMeasure μ (fun j (z : K) => w j z) atTop (fun z => g z) :=
  ⟨Measure.count, ⟨fun _ _ ne => Measure.count_ne_zero ne⟩,
    patch_measure_of_uniform h Measure.count⟩

end Real
