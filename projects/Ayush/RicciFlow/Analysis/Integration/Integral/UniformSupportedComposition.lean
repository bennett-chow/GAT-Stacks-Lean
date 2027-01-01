/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Order.Compact

/-! # Nonlinear integrals of one uniform sequence with common finite support -/
open Filter MeasureTheory Set
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A continuous scalar function vanishing at zero preserves integral convergence
for a uniformly convergent sequence with common finite-measure support. The
ambient measure may be infinite and no common bound on initial terms is needed. -/
theorem integral_comp_tendsto_of_uniform_common_support
    {v : ℕ → X → ℝ} {u : X → ℝ} {K : Set X} {B : ℝ}
    (hK : MeasurableSet K) (hμK : μ K ≠ ⊤)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hvs : ∀ j x, x ∉ K → v j x = 0) (hus : ∀ x, x ∉ K → u x = 0)
    (huB : ∀ x ∈ K, ‖u x‖ ≤ B) (hl : TendstoUniformly v u atTop)
    {F : ℝ → ℝ} (hF : Continuous F) (hF0 : F 0 = 0) :
    Tendsto (fun j => ∫ x, F (v j x) ∂μ) atTop (𝓝 (∫ x, F (u x) ∂μ)) := by
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hμK.lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuousOn : ContinuousOn F (Icc (-(max B 0 + 1)) (max B 0 + 1)))
  have hb : ∀ᶠ j in atTop, ∀ x ∈ K, ‖v j x‖ ≤ max B 0 + 1 := by
    filter_upwards [(Metric.tendstoUniformly_iff.1 hl) 1 zero_lt_one] with j hj x hx
    have hd : ‖u x - v j x‖ ≤ 1 := (hj x).le
    have ht := norm_add_le (v j x - u x) (u x)
    rw [sub_add_cancel, norm_sub_rev] at ht
    linarith [huB x hx, le_max_left B 0]
  have ht : Tendsto (fun j => ∫ x in K, F (v j x) ∂μ) atTop
      (𝓝 (∫ x in K, F (u x) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : X => max C 0)
    · exact Eventually.of_forall fun j => hF.comp_aestronglyMeasurable
        ((hv j).mono_measure Measure.restrict_le_self)
    · filter_upwards [hb] with j hj
      filter_upwards [ae_restrict_mem hK] with x hx
      have hmem : v j x ∈ Icc (-(max B 0 + 1)) (max B 0 + 1) := by
        exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hj x hx)
      exact (hC _ hmem).trans (le_max_left _ _)
    · exact integrable_const _
    · exact Eventually.of_forall fun x => hF.continuousAt.tendsto.comp (hl.tendsto_at x)
  have hvint (j : ℕ) : (∫ x in K, F (v j x) ∂μ) = ∫ x, F (v j x) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hvs j x hx, hF0]
  have huint : (∫ x in K, F (u x) ∂μ) = ∫ x, F (u x) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hus x hx, hF0]
  rw [huint] at ht
  exact ht.congr' (Eventually.of_forall hvint)

end RicciFlow.Analysis.Integration.Integral
