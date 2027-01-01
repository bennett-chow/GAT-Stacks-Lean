/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MovingTest

/-!
# Moving tests against signed densities with bounded absolute mass

A uniform bound on the integrals of the absolute densities replaces positivity
and probability normalization. Both the densities and the base measures may
vary. This applies in particular to signed finite parametrices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- Uniformly changing a test has vanishing effect against signed densities
whose absolute masses are uniformly bounded, even for varying base measures. -/
theorem integral_signed_density_mul_sub_tendsto_zero_of_uniform
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    (μ : ι → Measure X) (u h : ι → X → ℝ) (h₀ : X → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᶠ i in l, Integrable (u i) (μ i) ∧
      (∫ x, |u i x| ∂μ i) ≤ B ∧ Integrable (fun x => u i x * h i x) (μ i) ∧
      Integrable (fun x => u i x * h₀ x) (μ i))
    (hh : TendstoUniformly h h₀ l) :
    Tendsto (fun i => (∫ x, u i x * h i x ∂μ i) - (∫ x, u i x * h₀ x ∂μ i))
      l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB1 : 0 < B + 1 := by linarith
  have hδ : 0 < ε / (2 * (B + 1)) := by positivity
  filter_upwards [hu, (Metric.tendstoUniformly_iff.mp hh) _ hδ] with i hi hh'
  rw [Real.dist_eq, sub_zero, ← integral_sub hi.2.2.1 hi.2.2.2]
  have hb : |∫ x, u i x * h i x - u i x * h₀ x ∂μ i| ≤
      (ε / (2 * (B + 1))) * ∫ x, |u i x| ∂μ i := by
    have he := norm_integral_le_of_norm_le
      (f := fun x => u i x * h i x - u i x * h₀ x)
      (hi.1.abs.const_mul (ε / (2 * (B + 1)))) (Eventually.of_forall fun x => by
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hd : |h i x - h₀ x| ≤ ε / (2 * (B + 1)) := by
          simpa only [Real.dist_eq, abs_sub_comm] using (hh' x).le
        nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (u i x))])
    simpa only [Real.norm_eq_abs, integral_const_mul] using he
  calc
    _ ≤ (ε / (2 * (B + 1))) * B :=
      hb.trans (mul_le_mul_of_nonneg_left hi.2.1 hδ.le)
    _ ≤ (ε / (2 * (B + 1))) * (B + 1) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Fixed-test weak convergence extends to uniformly converging moving tests
for the same signed densities and varying measures. -/
theorem tendsto_integral_signed_density_mul_of_uniform
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    (μ : ι → Measure X) (u h : ι → X → ℝ) (h₀ : X → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᶠ i in l, Integrable (u i) (μ i) ∧
      (∫ x, |u i x| ∂μ i) ≤ B ∧ Integrable (fun x => u i x * h i x) (μ i) ∧
      Integrable (fun x => u i x * h₀ x) (μ i))
    (hh : TendstoUniformly h h₀ l) {a : ℝ}
    (hl : Tendsto (fun i => ∫ x, u i x * h₀ x ∂μ i) l (𝓝 a)) :
    Tendsto (fun i => ∫ x, u i x * h i x ∂μ i) l (𝓝 a) := by
  have h := (integral_signed_density_mul_sub_tendsto_zero_of_uniform μ u h h₀ hB hu hh).add hl
  simpa only [sub_add_cancel, zero_add] using h

/-- On a compact space, joint continuity of the moving test suffices for a
signed weak limit. No positivity of the density or finiteness of the base
measure is required. -/
theorem tendsto_integral_signed_density_mul_of_continuousOn
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set T} {q : T} (hq : q ∈ S) {l : Filter T} (hl : l ≤ 𝓝[S] q)
    (μ : T → Measure X) (u h : T → X → ℝ)
    (hh : ContinuousOn (Function.uncurry h) (S ×ˢ univ)) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᶠ i in l, Integrable (u i) (μ i) ∧ (∫ x, |u i x| ∂μ i) ≤ B) {a : ℝ}
    (hlim : Tendsto (fun i => ∫ x, u i x * h q x ∂μ i) l (𝓝 a)) :
    Tendsto (fun i => ∫ x, u i x * h i x ∂μ i) l (𝓝 a) := by
  have hc (t : T) (ht : t ∈ S) : Continuous (h t) :=
    hh.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hi (t : T) (ht : t ∈ S) (i : T) (hi : Integrable (u i) (μ i)) :
      Integrable (fun x => u i x * h t x) (μ i) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hc t ht).continuousOn
    exact hi.mul_bdd (hc t ht).aestronglyMeasurable
      (Eventually.of_forall fun x => hC x (mem_univ x))
  have huni := RicciFlow.Topology.tendstoUniformly_of_continuousOn_common_compact_support
    hq isCompact_univ hh (fun _ _ x hx => (hx (mem_univ x)).elim)
  apply tendsto_integral_signed_density_mul_of_uniform μ u h (h q) hB ?_ ?_ hlim
  · filter_upwards [hu, hl self_mem_nhdsWithin] with i hi' hiS
    exact ⟨hi'.1, hi'.2, hi i hiS i hi'.1, hi q hq i hi'.1⟩
  · rw [Metric.tendstoUniformly_iff] at huni ⊢
    exact fun ε hε => (huni ε hε).filter_mono hl

end RicciFlow.Analysis.Integration.Measure
