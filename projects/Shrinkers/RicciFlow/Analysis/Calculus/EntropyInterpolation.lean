/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# Scalar entropy interpolation

Exact exponent paths, logarithmic derivatives and entropy cancellation.
These reusable calculus lemmas do not assert hypercontractivity of a kernel.
The actual moving - measure integral derivative remains a separate producer.
-/
set_option autoImplicit false
open Set
namespace Real
/-- The exact exponent path has the derivative used in the entropy cancellation. -/
theorem exponent_path_hasDerivAt {b r q T : ℝ} (hr : r < b) :
    HasDerivAt (fun a : ℝ => 1 + (q - 1) * T / (b - a))
      (((1 + (q - 1) * T / (b - r)) - 1) / (b - r)) r := by
  have h := ((hasDerivAt_const r ((q - 1) * T)).div
    ((hasDerivAt_id r).const_sub b) (sub_pos.mpr hr).ne').const_add 1
  change HasDerivAt (fun a : ℝ => 1 + (q - 1) * T / (b - a))
    ((0 * (b - r) - (q - 1) * T * (-1)) / (b - r) ^ 2) r at h
  convert h using 1
  field_simp [(sub_pos.mpr hr).ne']
  ring

/-- Chain rule for a positive power integral and a varying positive exponent. -/
theorem log_power_path_hasDerivAt {p Z : ℝ → ℝ} {r p' L J : ℝ}
    (hp : 0 < p r) (hZ : 0 < Z r) (hp' : HasDerivAt p p' r)
    (hZ' : HasDerivAt Z (p' / (p r) * L - (p r - 1) / (p r) * J) r) :
    HasDerivAt (fun a => Real.log (Z a) / p a)
      ((p' * (L - Z r * Real.log (Z r)) - (p r - 1) * J) / ((p r) ^ 2 * Z r)) r := by
  have h := (hZ'.log hZ.ne').div hp' hp.ne'
  convert h using 1
  field_simp
  ring

/-- The logarithmic Sobolev inequality cancels the exponent - path derivative. -/
theorem log_power_path_derivative_nonpos {p Z p' L J τ : ℝ}
    (hp : 0 < p) (hZ : 0 < Z) (hp' : 0 ≤ p') (hJ : 0 ≤ J)
    (hLSI : L - Z * Real.log Z ≤ τ * J) (hpath : p' * τ ≤ p - 1) :
    (p' * (L - Z * Real.log Z) - (p - 1) * J) / (p ^ 2 * Z) ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hLSI hp'
  have h₂ := mul_le_mul_of_nonneg_right hpath hJ
  nlinarith only [h₁,h₂]

/-- Endpoint monotonicity requires continuity only at the ends and derivatives inside. -/
theorem log_power_path_antitone {a b : ℝ} {p Z p' L J τ : ℝ → ℝ}
    (hpcont : ContinuousOn p (Icc a b)) (hZcont : ContinuousOn Z (Icc a b))
    (hp : ∀ r ∈ Icc a b, 0 < p r) (hZ : ∀ r ∈ Icc a b, 0 < Z r)
    (hpderiv : ∀ r ∈ Ioo a b, HasDerivAt p (p' r) r)
    (hZderiv : ∀ r ∈ Ioo a b,
      HasDerivAt Z (p' r / (p r) * L r - (p r - 1) / (p r) * J r) r)
    (hp' : ∀ r ∈ Ioo a b, 0 ≤ p' r) (hJ : ∀ r ∈ Ioo a b, 0 ≤ J r)
    (hLSI : ∀ r ∈ Ioo a b, L r - Z r * Real.log (Z r) ≤ τ r * J r)
    (hpath : ∀ r ∈ Ioo a b, p' r * τ r ≤ p r - 1) :
    AntitoneOn (fun r => Real.log (Z r) / p r) (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · exact (hZcont.log (fun r hr => (hZ r hr).ne')).div hpcont
      (fun r hr => (hp r hr).ne')
  · intro r hr
    rw [interior_Icc] at hr
    exact (log_power_path_hasDerivAt (hp r (Ioo_subset_Icc_self hr))
      (hZ r (Ioo_subset_Icc_self hr)) (hpderiv r hr)
      (hZderiv r hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    rw [(log_power_path_hasDerivAt (hp r (Ioo_subset_Icc_self hr))
      (hZ r (Ioo_subset_Icc_self hr)) (hpderiv r hr) (hZderiv r hr)).deriv]
    exact log_power_path_derivative_nonpos (hp r (Ioo_subset_Icc_self hr))
      (hZ r (Ioo_subset_Icc_self hr)) (hp' r hr) (hJ r hr) (hLSI r hr) (hpath r hr)
end Real
