import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! Uniform coercivity of a continuous positive quadratic family on a compact parameter set. -/
noncomputable section
open Set

/-- A positive homogeneous quadratic family has a positive uniform lower bound on a compact
parameter set, with respect to the original norm of its finite-dimensional model space. -/
theorem exists_uniform_quadratic_norm_lower_bound
    {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {C : Set P} (hC : IsCompact C) (q : P → F → ℝ)
    (hq : ContinuousOn (fun z : P × F => q z.1 z.2) (C ×ˢ Metric.sphere 0 1))
    (hpos : ∀ x ∈ C, ∀ v : F, v ≠ 0 → 0 < q x v)
    (hsmul : ∀ x ∈ C, ∀ r : ℝ, ∀ v : F, q x (r • v) = r ^ 2 * q x v) :
    ∃ b > 0, ∀ x ∈ C, ∀ v : F, b * ‖v‖ ^ 2 ≤ q x v := by
  have hs := hC.prod (isCompact_sphere (0 : F) 1)
  have hmin : ∃ b > 0, ∀ z ∈ C ×ˢ Metric.sphere (0 : F) 1, b ≤ q z.1 z.2 := by
    by_cases hn : (C ×ˢ Metric.sphere (0 : F) 1).Nonempty
    · obtain ⟨z, hz, hm⟩ := hs.exists_isMinOn hn hq
      have hz0 : z.2 ≠ 0 := by
        intro h
        simpa [h, Metric.mem_sphere] using hz.2
      exact ⟨q z.1 z.2, hpos z.1 hz.1 z.2 hz0, hm⟩
    · exact ⟨1, zero_lt_one, fun z hz => False.elim (hn ⟨z, hz⟩)⟩
  obtain ⟨b, hb, hbound⟩ := hmin
  refine ⟨b, hb, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hsmul x hx 0 (0 : F)
    simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul, norm_zero,
      mul_zero] using hz.ge
  · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let w := ‖v‖⁻¹ • v
    have hw : w ∈ Metric.sphere (0 : F) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, w, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hvn
    have hrecover : ‖v‖ • w = v := by
      simp only [w, smul_smul, mul_inv_cancel₀ hvn, one_smul]
    have h := mul_le_mul_of_nonneg_left (hbound (x, w) ⟨hx, hw⟩) (sq_nonneg ‖v‖)
    rw [← hsmul x hx ‖v‖ w, hrecover] at h
    simpa only [mul_comm] using h
