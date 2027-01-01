/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBuffer
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Integral transfer for cutoff weak-splitting tests

The gradient defect is one outside the support of the cutoff coordinate,
whereas the heat residual is zero. The constant contribution is retained
exactly; dropping it would invalidate transfer to the closed approximations.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A defect equal to one off the comparison domain has a compact correction.
In particular its whole-space integral is not its integral over that domain. -/
theorem cutoff_defect_integral_eq_one_add_correction
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (defect : X → ℝ) (hi : Integrable defect μ) (K : Set X)
    (hout : ∀ x, x ∉ K → defect x = 1) :
    (∫ x, defect x ∂μ) = 1 + ∫ x in K, defect x - 1 ∂μ := by
  have he := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := μ) (s := K) (f := fun x => defect x - 1)
    (fun x hx => by rw [hout x hx, sub_self])
  rw [he, integral_sub hi (integrable_const 1)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- The heat residual, which vanishes off its compact support, transfers
without a complement-mass term. -/
theorem cutoff_heat_integral_eq_compact_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (residual : X → ℝ) (K : Set X)
    (hout : ∀ x, x ∉ K → residual x = 0) :
    (∫ x, residual x ∂μ) = ∫ x in K, residual x ∂μ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm

/-- Weak kernel convergence and uniform convergence of bounded continuous
compact corrections transfer the actual integrals, including varying tests. -/
theorem varying_kernel_test_integral_tendsto
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μ : ProbabilityMeasure X} {ν : ι → ProbabilityMeasure X}
    (hν : Tendsto ν l (𝓝 μ)) (f : X →ᵇ ℝ) (f' : ι → X →ᵇ ℝ)
    (hf : Tendsto f' l (𝓝 f)) :
    Tendsto (fun i => ∫ x, f' i x ∂(ν i : Measure X)) l (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hfixed := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
  have hnorm : Tendsto (fun i => ‖f' i - f‖) l (𝓝 0) := by
    simpa using (hf.sub_const f).norm
  have herror : Tendsto (fun i => ∫ x, f' i x - f x ∂(ν i : Measure X)) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) hnorm
    have hb := norm_integral_le_of_norm_le_const
      (μ := (ν i : Measure X)) (f := fun x => f' i x - f x)
      (Eventually.of_forall (fun x => (f' i - f).norm_coe_le_norm x))
    simpa only [probReal_univ, mul_one] using hb
  have hsum : Tendsto (fun i => (∫ x, f' i x - f x ∂(ν i : Measure X)) +
      ∫ x, f x ∂(ν i : Measure X)) l (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
    simpa only [zero_add] using herror.add hfixed
  apply hsum.congr
  intro i
  rw [integral_sub ((f' i).integrable _) (f.integrable _)]
  ring

/-- The constant outside-support gradient error passes exactly under kernel
convergence. The compact correction is what is approximated uniformly. -/
theorem cutoff_defect_integral_tendsto
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μ : ProbabilityMeasure X} {ν : ι → ProbabilityMeasure X}
    (hν : Tendsto ν l (𝓝 μ)) (correction : X →ᵇ ℝ) (correction' : ι → X →ᵇ ℝ)
    (hc : Tendsto correction' l (𝓝 correction)) :
    Tendsto (fun i => ∫ x, 1 + correction' i x ∂(ν i : Measure X)) l
      (𝓝 (∫ x, 1 + correction x ∂(μ : Measure X))) := by
  have h := varying_kernel_test_integral_tendsto hν correction correction' hc
  have he (ρ : ProbabilityMeasure X) (c : X →ᵇ ℝ) :
      (∫ x, 1 + c x ∂(ρ : Measure X)) = 1 + ∫ x, c x ∂(ρ : Measure X) := by
    rw [integral_add (integrable_const 1) (c.integrable _)]
    simp
  simp_rw [he]
  exact h.const_add 1



/-- Uniform convergence of local kernel densities transfers compact test
moments uniformly in time. The weight can be the cutoff coordinate squared,
a compact heat residual, or the compact correction to the gradient defect. -/
theorem compact_kernel_integrals_converge_uniformly
    {X T ι : Type*} [MeasurableSpace X] {l : Filter ι}
    (m : Measure X) {K : Set X} (hm : m K < ∞) (J : Set T)
    (f : T → X → ℝ) (ρ : T → X → ℝ) (ρ' : ι → T → X → ℝ)
    (hi : ∀ t ∈ J, IntegrableOn (fun x => f t x * ρ t x) K m)
    (hi' : ∀ n t, t ∈ J → IntegrableOn (fun x => f t x * ρ' n t x) K m)
    {C : ℝ} (hCpos : 0 ≤ C) (hC : ∀ t ∈ J, ∀ x ∈ K, |f t x| ≤ C)
    (hρ : ∀ δ > 0, ∀ᶠ n in l, ∀ t ∈ J, ∀ x ∈ K, |ρ' n t x - ρ t x| ≤ δ) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ t ∈ J,
      |(∫ x in K, f t x * ρ' n t x ∂m) - ∫ x in K, f t x * ρ t x ∂m| < ε := by
  intro ε hε
  let δ := ε / (C * m.real K + 1)
  have hV : 0 ≤ C * m.real K := mul_nonneg hCpos measureReal_nonneg
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hb : C * δ * m.real K < ε := by
    calc
      C * δ * m.real K = δ * (C * m.real K) := by ring
      _ < δ * (C * m.real K + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := by dsimp [δ]; field_simp
  filter_upwards [hρ δ hδ] with n hn
  intro t ht
  exact (compact_kernel_integral_error_le m hm (f t) (ρ t) (ρ' n t)
    (hi t ht) (hi' n t ht) (hC t ht) (hn t ht)).trans_lt hb

end RicciFlow.VolumeDichotomy
