/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StationaryCurve
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum

/-! # Stationarity under projection and logarithms -/

open Filter
open scoped Topology

namespace HasStationarySecond

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- At a stationary point of a twice continuously differentiable curve,
both of the derivatives in the definition are genuine derivatives. -/
theorem of_contDiffAt {f : ℝ → A} (hc : ContDiffAt ℝ 2 f 0) (h0 : deriv f 0 = 0) :
    HasStationarySecond f (deriv (deriv f) 0) := by
  have hd : ContDiffAt ℝ 1 (deriv f) 0 := hc.derivWithin (by norm_num)
  refine ⟨?_, ?_, (hd.differentiableAt (by simp)).hasDerivAt⟩
  · filter_upwards [hc.eventually (by simp)] with t ht using ht.differentiableAt (by norm_num)
  · simpa only [h0] using (hc.differentiableAt (by norm_num)).hasDerivAt

/-- Taking a real part commutes with both real derivatives. -/
theorem re {f : ℝ → ℂ} {b : ℂ} (h : HasStationarySecond f b) :
    HasStationarySecond (fun t => (f t).re) b.re := by
  have he : deriv (fun t => (f t).re) =ᶠ[𝓝 0] fun t => (deriv f t).re := by
    filter_upwards [h.1] with t ht using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.1] with t ht using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).differentiableAt
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h.2.1
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h.2.2).congr_of_eventuallyEq he

/-- The second derivative of a logarithm at a nonzero stationary point
has no square of a first derivative. -/
theorem log {f : ℝ → ℝ} {b : ℝ} (h : HasStationarySecond f b) (h0 : f 0 ≠ 0) :
    HasStationarySecond (fun t => Real.log (f t)) (b / f 0) := by
  have ne := h.2.1.continuousAt.eventually_ne h0
  have he : deriv (fun t => Real.log (f t)) =ᶠ[𝓝 0] fun t => deriv f t / f t := by
    filter_upwards [h.1, ne] with t ht hn using (ht.hasDerivAt.log hn).deriv
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.1, ne] with t ht hn using (ht.hasDerivAt.log hn).differentiableAt
  · simpa only [zero_div] using h.2.1.log h0
  · refine HasDerivAt.congr_of_eventuallyEq ?_ he
    simpa [div_eq_mul_inv, pow_two, h0, mul_assoc] using! h.2.2.div h.2.1 h0

end HasStationarySecond
