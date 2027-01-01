import IndexTheory.SpinCIndex.LocalHeatAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniqueness of the integrated constant term in a four-dimensional heat
expansion. A constant genuine analytic trace and a vanishing integrated error
force the negative-power coefficients to vanish after integration. No pointwise
cancellation or characteristic-number formula is assumed. -/

open Filter Set
open scoped Topology
namespace IndexTheory.SpinCIndex.HeatCoefficientExtractionConsumer

/-- A convergent dimension-four Laurent expansion of a constant has vanishing
negative-power coefficients and the indicated constant term. This algebraic
limit lemma is independent of geometry and permits all real coefficients. -/
theorem constant_eq_second_coefficient_of_remainder_limit
    (k c a0 a1 a2 : ℝ) (hc : c ≠ 0)
    (R : ℝ → ℝ) (hR : Tendsto R (𝓝[>] 0) (𝓝 0))
    (he : ∀ t : ℝ, 0 < t → t ≤ 1 →
      k = c * (t ^ 2)⁻¹ * (a0 + t * a1 + t ^ 2 * a2) + R t) :
    a0 = 0 ∧ a1 = 0 ∧ k = c * a2 := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he0 : (fun t : ℝ => t ^ 2 * k - t ^ 2 * R t) =ᶠ[𝓝[>] 0]
      (fun t => c * (a0 + t * a1 + t ^ 2 * a2)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [he t ht.1 ht.2.le]
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  have hl0 : Tendsto (fun t : ℝ => t ^ 2 * k - t ^ 2 * R t)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hid.pow 2).mul_const k).sub ((hid.pow 2).mul hR)
  have hr0 : Tendsto (fun t : ℝ => c * (a0 + t * a1 + t ^ 2 * a2))
      (𝓝[>] 0) (𝓝 (c * a0)) := by
    simpa using (((hid.mul_const a1).const_add a0).add ((hid.pow 2).mul_const a2)).const_mul c
  have ha0 : a0 = 0 := (mul_eq_zero.mp (tendsto_nhds_unique (hl0.congr' he0) hr0).symm).resolve_left hc
  have he1 : (fun t : ℝ => t * k - t * R t) =ᶠ[𝓝[>] 0]
      (fun t => c * (a1 + t * a2)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [he t ht.1 ht.2.le, ha0]
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  have hl1 : Tendsto (fun t : ℝ => t * k - t * R t)
      (𝓝[>] 0) (𝓝 0) := by simpa using (hid.mul_const k).sub (hid.mul hR)
  have hr1 : Tendsto (fun t : ℝ => c * (a1 + t * a2))
      (𝓝[>] 0) (𝓝 (c * a1)) := by
    simpa using ((hid.mul_const a2).const_add a1).const_mul c
  have ha1 : a1 = 0 := (mul_eq_zero.mp (tendsto_nhds_unique (hl1.congr' he1) hr1).symm).resolve_left hc
  have he2 : (fun _ : ℝ => k) =ᶠ[𝓝[>] 0] (fun t => c * a2 + R t) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [he t ht.1 ht.2.le, ha0, ha1]
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  have hr2 : Tendsto (fun t : ℝ => c * a2 + R t) (𝓝[>] 0) (𝓝 (c * a2)) := by
    simpa using hR.const_add (c * a2)
  exact ⟨ha0, ha1, tendsto_nhds_unique tendsto_const_nhds (hr2.congr' he2.symm)⟩

#check @constant_eq_second_coefficient_of_remainder_limit
#print axioms constant_eq_second_coefficient_of_remainder_limit
end IndexTheory.SpinCIndex.HeatCoefficientExtractionConsumer
