/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Passing an actual kernel-potential floor to its pointwise limit

At a positive limiting density this is continuity of the logarithm. At a
zero density, Lean's real logarithm convention is handled separately; the
small-age normalization has nonpositive logarithm.
-/
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing

/-- A uniform source potential floor passes to the literal pointwise
kernel limit, including its zero-density points. -/
theorem kernelPotential_floor_of_pointwise_limit
    {K A : ℕ → ℝ} {k a C : ℝ}
    (hK : Tendsto K atTop (𝓝 k)) (hA : Tendsto A atTop (𝓝 a))
    (hC : 0 ≤ C) (ha : a ≤ 0)
    (hfloor : ∀ᶠ i in atTop, -C ≤ -Real.log (K i) - A i) :
    -C ≤ -Real.log k - a := by
  by_cases hk : k = 0
  · simp only [hk, Real.log_zero, neg_zero, zero_sub]
    linarith
  · exact ge_of_tendsto ((hK.log hk).neg.sub hA) hfloor

end RicciFlow.VolumeDichotomy.Closing
