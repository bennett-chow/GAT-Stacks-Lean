/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import RicciFlow.Topology.ContinuousMap.CompactSupportFamily

/-! # Uniformly moving tests against varying subprobability densities -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- Uniformly replacing a test changes its weighted integral by a quantity
tending to zero, even when the base measure and the density both vary.
Only the actual density mass is bounded; the base measure may be infinite. -/
theorem integral_density_mul_sub_tendsto_zero_of_uniform
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    (μ : ι → Measure X) (u h : ι → X → ℝ) (h₀ : X → ℝ)
    (hu : ∀ᶠ i in l, Integrable (u i) (μ i) ∧ (∀ᵐ x ∂μ i, 0 ≤ u i x) ∧
      (∫ x, u i x ∂μ i) ≤ 1 ∧ Integrable (fun x => u i x * h i x) (μ i) ∧
      Integrable (fun x => u i x * h₀ x) (μ i))
    (hh : TendstoUniformly h h₀ l) :
    Tendsto (fun i => (∫ x, u i x * h i x ∂μ i) - (∫ x, u i x * h₀ x ∂μ i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu, (Metric.tendstoUniformly_iff.mp hh) (ε / 2) (half_pos hε)] with i hi hh'
  rw [Real.dist_eq, sub_zero, ← integral_sub hi.2.2.2.1 hi.2.2.2.2]
  have hb : |∫ x, u i x * h i x - u i x * h₀ x ∂μ i| ≤
      (ε / 2) * ∫ x, u i x ∂μ i := by
    have he := norm_integral_le_of_norm_le
      (f := fun x => u i x * h i x - u i x * h₀ x) (hi.1.const_mul (ε / 2)) (by
      filter_upwards [hi.2.1] with x hx
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hx, Real.norm_eq_abs]
      have hd : |h i x - h₀ x| ≤ ε / 2 := by
        simpa only [Real.dist_eq, abs_sub_comm] using (hh' x).le
      nlinarith [mul_le_mul_of_nonneg_left hd hx])
    simpa only [Real.norm_eq_abs, integral_const_mul] using he
  exact (hb.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hi.2.2.1 (half_pos hε).le)).trans_lt (half_lt_self hε)

/-- A fixed-test weak limit extends to uniformly converging moving tests for
the same subprobability densities and varying measures. -/
theorem tendsto_integral_density_mul_of_uniform
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    (μ : ι → Measure X) (u h : ι → X → ℝ) (h₀ : X → ℝ)
    (hu : ∀ᶠ i in l, Integrable (u i) (μ i) ∧ (∀ᵐ x ∂μ i, 0 ≤ u i x) ∧
      (∫ x, u i x ∂μ i) ≤ 1 ∧ Integrable (fun x => u i x * h i x) (μ i) ∧
      Integrable (fun x => u i x * h₀ x) (μ i))
    (hh : TendstoUniformly h h₀ l) {a : ℝ}
    (hl : Tendsto (fun i => ∫ x, u i x * h₀ x ∂μ i) l (𝓝 a)) :
    Tendsto (fun i => ∫ x, u i x * h i x ∂μ i) l (𝓝 a) := by
  have h := (integral_density_mul_sub_tendsto_zero_of_uniform μ u h h₀ hu hh).add hl
  simpa only [sub_add_cancel, zero_add] using h

/-- A continuous moving compact cutoff may be used in a fixed-test weak limit.
The density has mass at most one, while the underlying measures may vary and
may have infinite total mass. -/
theorem tendsto_integral_density_mul_continuous_cutoff
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set T} {q : T} (hq : q ∈ S) {l : Filter T} (hl : l ≤ 𝓝[S] q)
    {K : Set X} (hK : IsCompact K) (μ : T → Measure X) (u h : T → X → ℝ)
    (hh : ContinuousOn (Function.uncurry h) (S ×ˢ univ))
    (hz : ∀ t ∈ S, ∀ x ∉ K, h t x = 0)
    (hrange : ∀ t ∈ S, ∀ x, h t x ∈ Icc (0 : ℝ) 1)
    (hu : ∀ᶠ i in l, Integrable (u i) (μ i) ∧ (∀ᵐ x ∂μ i, 0 ≤ u i x) ∧
      (∫ x, u i x ∂μ i) ≤ 1) {a : ℝ}
    (hlim : Tendsto (fun i => ∫ x, u i x * h q x ∂μ i) l (𝓝 a)) :
    Tendsto (fun i => ∫ x, u i x * h i x ∂μ i) l (𝓝 a) := by
  have hc (t : T) (ht : t ∈ S) : Continuous (h t) :=
    hh.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hb (t : T) (ht : t ∈ S) (x : X) : ‖h t x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrange t ht x).1] using (hrange t ht x).2
  have huni := RicciFlow.Topology.tendstoUniformly_of_continuousOn_common_compact_support
    hq hK hh hz
  apply tendsto_integral_density_mul_of_uniform μ u h (h q) ?_ ?_ hlim
  · filter_upwards [hu, hl self_mem_nhdsWithin] with i hi hiS
    exact ⟨hi.1, hi.2.1, hi.2.2,
      hi.1.mul_bdd (hc i hiS).aestronglyMeasurable (Eventually.of_forall (hb i hiS)),
      hi.1.mul_bdd (hc q hq).aestronglyMeasurable (Eventually.of_forall (hb q hq))⟩
  · rw [Metric.tendstoUniformly_iff] at huni ⊢
    exact fun ε hε => (huni ε hε).filter_mono hl

end RicciFlow.Analysis.Integration.Measure
