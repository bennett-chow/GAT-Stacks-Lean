/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weighted continuous and entropy limits for bounded scalar approximations

A common bound and almost-everywhere convergence of measurable scalar functions
pass every continuous scalar nonlinearity through an integral with an arbitrary
integrable real weight. The theorem constructs all product integrability
conclusions, including the limit. It requires neither a finite ambient measure
nor positivity of the weight or approximants.

The entropy specialization uses the actual continuous `Real.negMulLog` on
squared values, so zero sets are included without a positive lower bound.
For compact-support smoothing, restrict to the common finite-volume compact
set and use the relevant bounded coefficient as the weight.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Entropy
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A common scalar bound and a.e. convergence imply integrability and convergence
of every continuous nonlinear transform weighted by an integrable real function. -/
theorem integral_weight_mul_continuous_tendsto_of_bounded
    {v : ℕ → X → ℝ} {u w : X → ℝ} {B : ℝ} {F : ℝ → ℝ}
    (hw : Integrable w μ) (hF : Continuous F)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (hB : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    (∀ n, Integrable (fun x => w x * F (v n x)) μ) ∧
      Integrable (fun x => w x * F (u x)) μ ∧
      Tendsto (fun n => ∫ x, w x * F (v n x) ∂μ) atTop
        (𝓝 (∫ x, w x * F (u x) ∂μ)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).exists_bound_of_continuousOn
    hF.continuousOn
  have hb (a : ℝ) (ha : ‖a‖ ≤ B) : ‖F a‖ ≤ max C 0 := by
    apply (hC a ?_).trans (le_max_left _ _)
    simpa only [Real.norm_eq_abs, abs_le, Set.mem_Icc] using ha
  have hu : AEStronglyMeasurable u μ := aestronglyMeasurable_of_tendsto_ae atTop hv hlim
  have huB : ∀ᵐ x ∂μ, ‖u x‖ ≤ B := by
    filter_upwards [hlim, ae_all_iff.mpr hB] with x hx hb'
    exact le_of_tendsto hx.norm (Filter.Eventually.of_forall hb')
  have hmajor : Integrable (fun x => ‖w x‖ * max C 0) μ := hw.norm.mul_const _
  have hvmeas (n : ℕ) : AEStronglyMeasurable (fun x => w x * F (v n x)) μ :=
    hw.aestronglyMeasurable.mul (hF.comp_aestronglyMeasurable (hv n))
  have hvbound (n : ℕ) : ∀ᵐ x ∂μ, ‖w x * F (v n x)‖ ≤ ‖w x‖ * max C 0 := by
    filter_upwards [hB n] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hx) (norm_nonneg _)
  refine ⟨fun n => hmajor.mono' (hvmeas n) (hvbound n), ?_, ?_⟩
  · apply hmajor.mono' (hw.aestronglyMeasurable.mul (hF.comp_aestronglyMeasurable hu))
    filter_upwards [huB] with x hx
    change ‖w x * F (u x)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hx) (norm_nonneg _)
  · apply tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ * max C 0)
      hvmeas hmajor hvbound
    filter_upwards [hlim] with x hx
    exact tendsto_const_nhds.mul ((hF.tendsto _).comp hx)

/-- Weighted square-entropy integrals converge for uniformly bounded scalar
approximations converging a.e., with all integrability conclusions. Zeros are included. -/
theorem integral_weight_mul_negMulLog_sq_tendsto_of_bounded
    {v : ℕ → X → ℝ} {u w : X → ℝ} {B : ℝ}
    (hw : Integrable w μ)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (hB : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    (∀ n, Integrable (fun x => w x * Real.negMulLog ((v n x) ^ 2)) μ) ∧
      Integrable (fun x => w x * Real.negMulLog ((u x) ^ 2)) μ ∧
      Tendsto (fun n => ∫ x, w x * Real.negMulLog ((v n x) ^ 2) ∂μ) atTop
        (𝓝 (∫ x, w x * Real.negMulLog ((u x) ^ 2) ∂μ)) :=
  integral_weight_mul_continuous_tendsto_of_bounded (v := v) (u := u)
    (F := fun z : ℝ => Real.negMulLog (z ^ 2)) hw
    (Real.continuous_negMulLog.comp (continuous_id.pow 2)) hv hB hlim

section CompactSupport
variable [TopologicalSpace X] [BorelSpace X] [T2Space X] [IsFiniteMeasureOnCompacts μ]

/-- A continuous nonlinearity vanishing at zero passes through weighted integrals
of a uniformly convergent sequence with common compact support. The continuous
weight need not be bounded globally, and no common bound on the sequence is assumed. -/
theorem integral_weight_mul_continuous_tendsto_of_uniform_compact_support
    {v : ℕ → X → ℝ} {u w : X → ℝ} {K : Set X} {F : ℝ → ℝ}
    (hK : IsCompact K) (hw : Continuous w) (hF : Continuous F) (hF0 : F 0 = 0)
    (hv : ∀ j, Continuous (v j)) (hu : Continuous u)
    (hvs : ∀ j, tsupport (v j) ⊆ K) (hus : tsupport u ⊆ K)
    (hl : TendstoUniformly v u atTop) :
    (∀ j, Integrable (fun x => w x * F (v j x)) μ) ∧
      Integrable (fun x => w x * F (u x)) μ ∧
      Tendsto (fun j => ∫ x, w x * F (v j x) ∂μ) atTop
        (𝓝 (∫ x, w x * F (u x) ∂μ)) := by
  have hz (j : ℕ) (x : X) (hx : x ∉ K) : w x * F (v j x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hvs j h)), hF0, mul_zero]
  have huz (x : X) (hx : x ∉ K) : w x * F (u x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hus h)), hF0, mul_zero]
  have hvi (j : ℕ) : Integrable (fun x => w x * F (v j x)) μ := by
    have h : IntegrableOn (fun x => w x * F (v j x)) K μ :=
      (hw.mul (hF.comp (hv j))).continuousOn.integrableOn_compact hK
    exact h.integrable_of_forall_notMem_eq_zero (hz j)
  have hui : Integrable (fun x => w x * F (u x)) μ := by
    have h : IntegrableOn (fun x => w x * F (u x)) K μ :=
      (hw.mul (hF.comp hu)).continuousOn.integrableOn_compact hK
    exact h.integrable_of_forall_notMem_eq_zero huz
  refine ⟨hvi, hui, ?_⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hl) 1 zero_lt_one)
  have hbound (j : ℕ) : ∀ᵐ x ∂μ.restrict K, ‖v (j + N) x‖ ≤ B + 1 := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hd : ‖v (j + N) x - u x‖ ≤ 1 := by
      simpa only [Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using
        (hN (j + N) (Nat.le_add_left N j) x).le
    have ht := norm_add_le (v (j + N) x - u x) (u x)
    rw [sub_add_cancel] at ht
    linarith [hB x hx]
  have hpoint : ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun j => v (j + N) x) atTop (𝓝 (u x)) := Eventually.of_forall fun x => by
    simpa only [Function.comp_def] using (hl.tendsto_at x).comp (tendsto_add_atTop_nat N)
  have h := integral_weight_mul_continuous_tendsto_of_bounded
    (hw.continuousOn.integrableOn_compact hK) hF
    (fun j => (hv (j + N)).aestronglyMeasurable) hbound hpoint
  apply (tendsto_add_atTop_iff_nat N).1
  have he : (∫ x in K, w x * F (u x) ∂μ) = ∫ x, w x * F (u x) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero huz
  rw [he] at h
  exact h.2.2.congr' (Eventually.of_forall fun j =>
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz (j + N)))

end CompactSupport
end RicciFlow.Analysis.Entropy
