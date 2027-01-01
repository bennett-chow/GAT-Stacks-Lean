/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.UniformTestIntegralLimit

/-! # Uniform fixed-test convergence for varying measures -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- A common compact-test norm bound controls all parameter-dependent measures.
Uniform convergence of the actual integrands on the test support then gives uniform
convergence of their actual signed pairings. No ambient finite volume is required. -/
theorem tendstoUniformlyOn_integral_mul_of_uniformOn_support
    {X Z ι : Type*} [MeasurableSpace X] {l : Filter ι}
    (μ : Z → Measure X) (f : ι → Z → X → ℝ) (v : Z → X → ℝ) (h : X → ℝ)
    {S : Set Z} {Q : Set X} (hs : Function.support h ⊆ Q)
    (hh : ∀ z ∈ S, Integrable h (μ z))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ z ∈ S, (∫ x, |h x| ∂μ z) ≤ B)
    (hf : ∀ᶠ i in l, ∀ z ∈ S, Integrable (fun x => f i z x * h x) (μ z))
    (hv : ∀ z ∈ S, Integrable (fun x => v z x * h x) (μ z))
    (hlim : TendstoUniformlyOn (fun i (p : Z × X) => f i p.1 p.2)
      (fun p => v p.1 p.2) l (S ×ˢ Q)) :
    TendstoUniformlyOn (fun i z => ∫ x, f i z x * h x ∂μ z)
      (fun z => ∫ x, v z x * h x ∂μ z) l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε / (2 * (B + 1)) := by positivity
  filter_upwards [hf, (Metric.tendstoUniformlyOn_iff.mp hlim) _ hδ] with i hi hu
  intro z hz
  have hb : |(∫ x, f i z x * h x ∂μ z) - ∫ x, v z x * h x ∂μ z| ≤
      (ε / (2 * (B + 1))) * B := by
    rw [← integral_sub (hi z hz) (hv z hz)]
    have hh' := norm_integral_le_of_norm_le
      (f := fun x => f i z x * h x - v z x * h x)
      ((hh z hz).abs.const_mul (ε / (2 * (B + 1)))) (Eventually.of_forall fun x => by
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hx : x ∈ Q
        · have hd : |f i z x - v z x| ≤ ε / (2 * (B + 1)) := by
            simpa only [Real.dist_eq, abs_sub_comm] using (hu (z, x) ⟨hz, hx⟩).le
          exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        · have hz0 : h x = 0 := by
            by_contra hn
            exact hx (hs hn)
          simp only [hz0, abs_zero, mul_zero, le_refl])
    have he : |∫ x, f i z x * h x - v z x * h x ∂μ z| ≤
        (ε / (2 * (B + 1))) * (∫ x, |h x| ∂μ z) := by
      simpa only [Real.norm_eq_abs, integral_const_mul] using hh'
    exact he.trans (mul_le_mul_of_nonneg_left (hbound z hz) hδ.le)
  have he : |(∫ x, f i z x * h x ∂μ z) - ∫ x, v z x * h x ∂μ z| < ε := by
    calc
      _ ≤ (ε / (2 * (B + 1))) * B := hb
      _ ≤ (ε / (2 * (B + 1))) * (B + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  simpa only [Real.dist_eq, abs_sub_comm] using he

end RicciFlow.Analysis.Integration.Measure
