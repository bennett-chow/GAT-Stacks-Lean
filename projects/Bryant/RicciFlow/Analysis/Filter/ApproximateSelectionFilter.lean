/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
/-! # Approximate selection on arbitrary filters
A supplied positive vanishing error allows one dependent choice of candidates
whose ENNReal costs tend to zero. No countability of the filter is imposed.
-/
open Filter
open scoped ENNReal Topology
namespace ENNReal
/-- A positive vanishing error lets approximate infima select a vanishing-cost
family on an arbitrary filter and arbitrary dependent domains. -/
theorem exists_tendsto_zero_of_eventually_exists_of_error
    {ι : Type*} {Y : ι → Type*} (l : Filter ι) (c : ∀ i, Y i → ℝ≥0∞)
    (hfinite : ∀ i, ∃ y, c i y ≠ ∞)
    (e : ι → ℝ≥0∞) (he : ∀ i, e i ≠ 0) (he0 : Tendsto e l (𝓝 0))
    (hsmall : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∃ y, c i y < ENNReal.ofReal r) :
    ∃ y : ∀ i, Y i, Tendsto (fun i => c i (y i)) l (𝓝 0) := by
  classical
  let d : ι → ℝ≥0∞ := fun i => ⨅ y, c i y
  have hd : ∀ i, d i ≠ ∞ := by
    intro i
    obtain ⟨y, hy⟩ := hfinite i
    exact ne_top_of_le_ne_top hy (iInf_le _ y)
  have hd0 : Tendsto d l (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    filter_upwards [hsmall r hrR] with i hi
    obtain ⟨y, hy⟩ := hi
    exact (iInf_le _ y).trans ((hy.trans (by simpa using hrε)).le)
  have hchoose : ∀ i, ∃ y, c i y < d i + e i := by
    intro i
    exact iInf_lt_iff.mp (ENNReal.lt_add_right (hd i) (he i))
  choose y hy using hchoose
  refine ⟨y, ?_⟩
  have hsum : Tendsto (fun i => d i + e i) l (𝓝 0) := by simpa using hd0.add he0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun i => (hy i).le)
end ENNReal
