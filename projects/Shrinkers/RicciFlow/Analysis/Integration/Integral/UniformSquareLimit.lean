/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Uniformly convergent bounded functions preserve weighted square integrals -/
open Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An integrable signed multiplier and a bounded uniform limit suffice for
convergence of the weighted square integrals. No common bound on all initial
terms of the sequence is required. -/
theorem integral_mul_sq_tendsto_of_uniform
    {v : ℕ → X → ℝ} {u P : X → ℝ} {B : ℝ}
    (hP : Integrable P μ) (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hu : ∀ x, ‖u x‖ ≤ B) (hl : TendstoUniformly v u atTop) :
    Tendsto (fun j => ∫ x, P x * v j x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, P x * u x ^ 2 ∂μ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hl) 1 zero_lt_one)
  apply (tendsto_add_atTop_iff_nat N).1
  apply tendsto_integral_of_dominated_convergence
    (fun x => ‖P x‖ * (max B 0 + 1) ^ 2)
    (fun j => hP.aestronglyMeasurable.mul ((hv (j + N)).pow 2))
    (hP.norm.mul_const _)
  · intro j
    apply Eventually.of_forall
    intro x
    have hd := (hN (j + N) (Nat.le_add_left N j) x).le
    have hb : ‖v (j + N) x‖ ≤ max B 0 + 1 := by
      have ht := norm_add_le (v (j + N) x - u x) (u x)
      rw [sub_add_cancel] at ht
      change ‖u x - v (j + N) x‖ ≤ 1 at hd
      rw [norm_sub_rev] at ht
      linarith [hu x, le_max_left B 0]
    change ‖P x * v (j + N) x ^ 2‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) (norm_nonneg _)
  · exact Eventually.of_forall fun x =>
      (((hl.tendsto_at x).comp (tendsto_add_atTop_nat N)).pow 2).const_mul (P x)

end RicciFlow.Analysis.Integration.Integral
