/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Remove compact-approximation errors after taking the actual integral limit -/
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral

/-- First take a convergent approximation limit, then send a uniform positive
error to zero. The coefficient is an arbitrary finite real number. -/
theorem le_limit_of_arbitrarily_small_eventual_errors
    {F : ℕ → ℝ} {A L C : ℝ} (hF : Tendsto F atTop (𝓝 L))
    (he : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, A ≤ F j + ε * C) : A ≤ L := by
  have hε (ε : ℝ) (hε : 0 < ε) : A ≤ L + ε * C :=
    ge_of_tendsto (hF.add_const (ε * C)) (he ε hε)
  have hc : Continuous (fun ε : ℝ => L + ε * C) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hl : Tendsto (fun ε : ℝ => L + ε * C) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hh := hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    change Tendsto (fun ε : ℝ => L + ε * C) (𝓝[>] (0 : ℝ)) (𝓝 (L + 0 * C)) at hh
    simpa only [zero_mul, add_zero] using hh
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε'
  exact hε ε hε'

end RicciFlow.Analysis.Integration.Integral
