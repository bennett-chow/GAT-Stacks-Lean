/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ExtendFrom

/-!
# Integrating a nonnegative derivative at finite one-sided endpoints

The derivative exists at every interior point and is nonnegative there.
The primitive has finite one-sided limits, without an endpoint derivative or
bounded-derivative assumption. These actual limits produce integrability
and the exact fundamental theorem on the full interval.
-/

open Set Filter MeasureTheory
open scoped Topology
namespace intervalIntegral
/-- A nonnegative actual derivative with finite one-sided endpoint limits is integrable. -/
private theorem integral_nonneg_derivative_integrable
    {a b A B : ℝ} (hab : a < b) {F f : ℝ → ℝ}
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt F (f r) r)
    (hnonneg : ∀ r ∈ Ioo a b, 0 ≤ f r)
    (hleft : Tendsto F (𝓝[>] a) (𝓝 A))
    (hright : Tendsto F (𝓝[<] b) (𝓝 B)) :
    IntervalIntegrable f volume a b := by
  have hc : ContinuousOn F (Ioo a b) := fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  have hext := continuousOn_Icc_extendFrom_Ioo hc hleft hright
  have heq : EqOn (extendFrom (Ioo a b) F) F (Ioo a b) := extendFrom_extends hc
  have hd (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (extendFrom (Ioo a b) F) (f r) r := by
    apply (hderiv r hr).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz
    exact heq hz
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := extendFrom (Ioo a b) F)
  · simpa only [uIcc_of_le hab.le] using hext
  · simpa only [min_eq_left hab.le, max_eq_right hab.le] using hd
  · simpa only [min_eq_left hab.le, max_eq_right hab.le] using hnonneg

/-- A nonnegative actual interior derivative and finite one-sided endpoint limits
produce both integrability and the exact fundamental theorem. -/
theorem integrable_and_integral_eq_sub_of_nonneg_hasDerivAt_of_tendsto
    {a b A B : ℝ} (hab : a < b) {F f : ℝ → ℝ}
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt F (f r) r)
    (hnonneg : ∀ r ∈ Ioo a b, 0 ≤ f r)
    (hleft : Tendsto F (𝓝[>] a) (𝓝 A))
    (hright : Tendsto F (𝓝[<] b) (𝓝 B)) :
    IntervalIntegrable f volume a b ∧ (∫ r in a..b, f r) = B - A := by
  have hi := integral_nonneg_derivative_integrable hab hderiv hnonneg hleft hright
  exact ⟨hi, integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv hi hleft hright⟩

end intervalIntegral
