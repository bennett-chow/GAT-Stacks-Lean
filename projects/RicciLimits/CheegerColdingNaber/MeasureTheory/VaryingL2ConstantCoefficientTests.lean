/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2CoefficientTests

/-! Scalar testing against actual coefficients converging to arbitrary constants. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- Strong convergence of an actual coefficient to any real constant passes
through a bounded varying multiplier and a bounded L2 scalar test. -/
theorem tendsto_integral_mul_of_varying_l2_constant_coefficients
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbabilityMeasure (X i))
    (f a b E W : ∀ i, Lp ℝ 2 (μ i : Measure (X i)))
    {C B z c : ℝ} (hf : ∀ᶠ i in l, ‖f i‖ ≤ B)
    (ha : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure (X i)), |a i x| ≤ C)
    (hW : ∀ i, W i =ᵐ[(μ i : Measure (X i))] fun x => a i x * E i x)
    (hab : Tendsto (fun i => ‖a i - b i‖) l (𝓝 0))
    (hE : Tendsto (fun i => ‖E i -
      (memLp_const c).toLp (fun _ : X i => c)‖) l (𝓝 0))
    (hpair : Tendsto (fun i => ∫ x, f i x * b i x ∂(μ i : Measure (X i))) l (𝓝 z)) :
    Tendsto (fun i => ∫ x, f i x * W i x ∂(μ i : Measure (X i))) l (𝓝 (c * z)) := by
  let const (i : ι) : Lp ℝ 2 (μ i : Measure (X i)) :=
    (memLp_const c).toLp (fun _ : X i => c)
  have hWa : Tendsto (fun i => ‖W i - c • a i‖) l (𝓝 0) := by
    apply Lp.tendsto_norm_mul_sub_zero (fun i => (μ i : Measure (X i)))
      E const W (fun i => c • a i) (fun i => a i) ha hW _ hE
    intro i
    filter_upwards [Lp.coeFn_smul c (a i),
      (memLp_const c : MemLp (fun _ : X i => c) 2 (μ i : Measure (X i))).coeFn_toLp]
        with x hx hy
    change const i x = c at hy
    simp only [hx, Pi.smul_apply, smul_eq_mul, hy, mul_comm]
  have hcab : Tendsto (fun i => ‖c • a i - c • b i‖) l (𝓝 0) := by
    simpa only [← smul_sub, norm_smul, mul_zero] using hab.const_mul ‖c‖
  have hWb : Tendsto (fun i => ‖W i - c • b i‖) l (𝓝 0) := by
    apply squeeze_zero (fun i => norm_nonneg _) _
      (by simpa only [add_zero] using hWa.add hcab)
    intro i
    simpa only [dist_eq_norm] using dist_triangle (W i) (c • a i) (c • b i)
  have heq (i : ι) (v : Lp ℝ 2 (μ i : Measure (X i))) :
      inner ℝ (f i) v = ∫ x, f i x * v x ∂(μ i : Measure (X i)) := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hp : Tendsto (fun i => inner ℝ (f i) (b i)) l (𝓝 z) := by
    simpa only [heq] using hpair
  have hcp : Tendsto (fun i => inner ℝ (f i) (c • b i)) l (𝓝 (c * z)) := by
    simpa only [inner_smul_right] using hp.const_mul c
  simpa only [heq] using tendsto_inner_of_norm_sub_zero f W (fun i => c • b i) hf hWb hcp
end MeasureTheory
