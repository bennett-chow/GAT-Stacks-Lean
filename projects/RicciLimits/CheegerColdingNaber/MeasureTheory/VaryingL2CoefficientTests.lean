/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2Multiplier
import CheegerColdingNaber.Analysis.InnerProductSpace.VaryingPairing
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual scalar testing with strongly convergent varying coefficients. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- A bounded moving scalar coefficient and an L2 coefficient converging to
one preserve the actual scalar test limit on varying probability spaces. -/
theorem tendsto_integral_mul_of_varying_l2_coefficients
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbabilityMeasure (X i))
    (f a b E W : ∀ i, Lp ℝ 2 (μ i : Measure (X i)))
    {C B z : ℝ} (hf : ∀ᶠ i in l, ‖f i‖ ≤ B)
    (ha : ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure (X i)), |a i x| ≤ C)
    (hW : ∀ i, W i =ᵐ[(μ i : Measure (X i))] fun x => a i x * E i x)
    (hab : Tendsto (fun i => ‖a i - b i‖) l (𝓝 0))
    (hE : Tendsto (fun i => ‖E i -
      (memLp_const (1 : ℝ)).toLp (fun _ : X i => (1 : ℝ))‖) l (𝓝 0))
    (hpair : Tendsto (fun i => ∫ x, f i x * b i x ∂(μ i : Measure (X i))) l (𝓝 z)) :
    Tendsto (fun i => ∫ x, f i x * W i x ∂(μ i : Measure (X i))) l (𝓝 z) := by
  let one (i : ι) : Lp ℝ 2 (μ i : Measure (X i)) :=
    (memLp_const (1 : ℝ)).toLp (fun _ : X i => (1 : ℝ))
  have hWa : Tendsto (fun i => ‖W i - a i‖) l (𝓝 0) := by
    apply Lp.tendsto_norm_mul_sub_zero (fun i => (μ i : Measure (X i))) E one W a
      (fun i => a i) ha hW _ hE
    intro i
    filter_upwards [(memLp_const (1 : ℝ) : MemLp (fun _ : X i => (1 : ℝ))
      2 (μ i : Measure (X i))).coeFn_toLp] with x hx
    change one i x = 1 at hx
    rw [hx, mul_one]
  have hWb : Tendsto (fun i => ‖W i - b i‖) l (𝓝 0) := by
    apply squeeze_zero (fun i => norm_nonneg _) _
      (by simpa only [add_zero] using hWa.add hab)
    intro i
    simpa only [dist_eq_norm] using dist_triangle (W i) (a i) (b i)
  have heq (i : ι) (v : Lp ℝ 2 (μ i : Measure (X i))) :
      inner ℝ (f i) v = ∫ x, f i x * v x ∂(μ i : Measure (X i)) := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hp : Tendsto (fun i => inner ℝ (f i) (b i)) l (𝓝 z) := by
    simpa only [heq] using hpair
  simpa only [heq] using tendsto_inner_of_norm_sub_zero f W b hf hWb hp
end MeasureTheory
