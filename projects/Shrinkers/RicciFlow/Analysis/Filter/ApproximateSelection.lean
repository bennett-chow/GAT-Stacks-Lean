/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity
/-! # Choosing a sequence with costs tending to zero
Select approximate infima in varying nonempty domains, with a vanishing error.
The conclusion produces one dependent sequence from eventual tolerance witnesses.
-/
open Filter
open scoped ENNReal Topology
namespace ENNReal
/-- Eventual arbitrarily small costs and finite candidates produce one sequence
of costs tending to zero. -/
theorem exists_tendsto_zero_of_eventually_exists {Y : ℕ → Type*}
    (c : ∀ n, Y n → ℝ≥0∞) (hfinite : ∀ n, ∃ y, c n y ≠ ∞)
    (hsmall : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∃ y, c n y < ENNReal.ofReal r) :
    ∃ y : ∀ n, Y n, Tendsto (fun n => c n (y n)) atTop (𝓝 0) := by
  classical
  let d : ℕ → ℝ≥0∞ := fun n => ⨅ y, c n y
  have hd : ∀ n, d n ≠ ∞ := by
    intro n
    obtain ⟨y, hy⟩ := hfinite n
    exact ne_top_of_le_ne_top hy (iInf_le _ y)
  have hd0 : Tendsto d atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    filter_upwards [hsmall r hrR] with n hn
    obtain ⟨y, hy⟩ := hn
    exact (iInf_le _ y).trans ((hy.trans (by simpa using hrε)).le)
  let e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have he : ∀ n, e n ≠ 0 := by intro n; dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hchoose : ∀ n, ∃ y, c n y < d n + e n := by
    intro n
    exact iInf_lt_iff.mp (ENNReal.lt_add_right (hd n) (he n))
  choose y hy using hchoose
  refine ⟨y, ?_⟩
  have hsum : Tendsto (fun n => d n + e n) atTop (𝓝 0) := by simpa using hd0.add he0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun n => (hy n).le)

end ENNReal
