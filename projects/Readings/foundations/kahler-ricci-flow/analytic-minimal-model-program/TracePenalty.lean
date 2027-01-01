/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TensorTrace

/-! # Constructing the two traced terms at contact

Use the upper bisectional curvature bound on each target direction.
Trace the lower form bound with the same orthonormal basis as in the
dual tensor test.
-/

open InnerProductSpace Laplacian

namespace Real

variable {ι : Type*} [Fintype ι] {B K c T : ℝ} {t p : ι → ℝ}

/-- The directions entering the target curvature need not have unit
length in the target metric. Their squared lengths are the tₖ. -/
theorem target_trace_le (total : ∑ k, t k = T)
    {b : ι → ι → ℝ} (bound : ∀ i k, b i k ≤ B * t k) (i : ι) :
    ∑ k, b i k ≤ B * T := by
  rw [← total, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => bound i k

/-- On each disk use the exact Laplacian of the divisor potential
and a lower bound for that of the difference of potentials. -/
theorem penalty_direction {P ℓ u : ℂ → ℝ} {d s : ℝ}
    (hK : 0 ≤ K) (hp : ContDiffAt ℝ 2 P 0)
    (hl : ContDiffAt ℝ 2 ℓ 0) (hu : ContDiffAt ℝ 2 u 0)
    (divisor : Δ P 0 = 4 * d) (form : 4 * (c * s - 1) ≤ Δ ℓ 0 - Δ u 0) :
    4 * (d + K * (c * s - 1)) ≤ Δ (P + K • (ℓ - u)) 0 := by
  have diff : ContDiffAt ℝ 2 (ℓ - u) 0 := hl.sub hu
  have sm : ContDiffAt ℝ 2 (K • (ℓ - u)) 0 := diff.const_smul K
  rw [hp.laplacian_add sm, laplacian_smul K diff,
    hl.laplacian_sub hu, divisor, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left form hK]

/-- The dimension cost is one for each complex direction. -/
theorem penalty_trace {P ℓ u : ι → ℂ → ℝ}
    (hK : 0 ≤ K) (total : ∑ k, t k = T) (hp : ∀ k, ContDiffAt ℝ 2 (P k) 0)
    (hl : ∀ k, ContDiffAt ℝ 2 (ℓ k) 0) (hu : ∀ k, ContDiffAt ℝ 2 (u k) 0)
    (divisor : ∀ k, Δ (P k) 0 = 4 * p k)
    (form : ∀ k, 4 * (c * t k - 1) ≤ Δ (ℓ k) 0 - Δ (u k) 0) :
    4 * ((∑ k, p k) + K * (c * T - Fintype.card ι)) ≤
      ∑ k, Δ (P k + K • (ℓ k - u k)) 0 := by
  calc
    _ = ∑ k, 4 * (p k + K * (c * t k - 1)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, total]
      simp
    _ ≤ _ := Finset.sum_le_sum fun k _ =>
      penalty_direction hK (hp k) (hl k) (hu k) (divisor k) (form k)

end Real
