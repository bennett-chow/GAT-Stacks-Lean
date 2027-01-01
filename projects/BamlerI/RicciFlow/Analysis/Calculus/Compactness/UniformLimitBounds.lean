/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Eventual uniform bounds from compact uniform convergence -/
set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace RicciFlow.Analysis.Calculus.Compactness
variable {X V ι : Type*} [TopologicalSpace X] [NormedAddCommGroup V]

/-- Uniform convergence to a continuous function on a compact set supplies a
single eventual bound on the whole set. No bound on an initial finite prefix is
required. -/
theorem exists_eventual_bound_of_uniform_limit {S : Set X} (hS : IsCompact S)
    {f : ι → X → V} {g : X → V} {l : Filter ι}
    (hg : ContinuousOn g S) (hfg : TendstoUniformlyOn f g l S) :
    ∃ C : ℝ≥0, ∀ᶠ n in l, ∀ x ∈ S, ‖f n x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hg
  refine ⟨⟨max (1 + B) 0, le_max_right _ _⟩, ?_⟩
  filter_upwards [tendstoUniformlyOn_iff.mp hfg 1 zero_lt_one] with n hn
  intro x hx
  have hdist : dist (f n x) (g x) ≤ 1 := by
    simpa only [dist_comm] using (hn x hx).le
  exact (norm_le_norm_add_const_of_dist_le hdist).trans
    (by change ‖g x‖ + 1 ≤ max (1 + B) 0
        linarith [hB x hx, le_max_left (1 + B) 0])

omit [TopologicalSpace X] in
/-- Finitely many eventually bounded families have one common eventual bound.
The target normed spaces may vary with the family index. -/
theorem exists_common_eventual_bound {α : Type*} [Finite α]
    {W : α → Type*} [∀ i, NormedAddCommGroup (W i)]
    (f : ∀ i, ι → X → W i) (S : Set X) (l : Filter ι)
    (h : ∀ i, ∃ C : ℝ≥0, ∀ᶠ n in l, ∀ x ∈ S, ‖f i n x‖ ≤ C) :
    ∃ C : ℝ≥0, ∀ᶠ n in l, ∀ i x, x ∈ S → ‖f i n x‖ ≤ C := by
  classical
  let := Fintype.ofFinite α
  choose C hC using h
  refine ⟨∑ i, C i, ?_⟩
  filter_upwards [eventually_all.mpr hC] with n hn
  intro i x hx
  exact (hn i x hx).trans (by
    exact_mod_cast (Finset.single_le_sum (fun j _ => (C j).coe_nonneg)
      (Finset.mem_univ i) : (C i : ℝ) ≤ ∑ j, (C j : ℝ)))

end RicciFlow.Analysis.Calculus.Compactness
