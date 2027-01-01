/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Fixed integrable test pairings under uniform convergence on its support -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- Uniform convergence only on the support of a fixed integrable test suffices
for convergence of its actual signed pairings. Product integrability is explicit;
no finite ambient measure or global uniform convergence is needed. -/
theorem tendsto_integral_mul_of_uniformOn_support
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    (f : ι → X → ℝ) (v h : X → ℝ) {S : Set X}
    (hh : Integrable h μ) (hs : Function.support h ⊆ S)
    (hf : ∀ᶠ i in l, Integrable (fun x => f i x * h x) μ)
    (hv : Integrable (fun x => v x * h x) μ)
    (hlim : TendstoUniformlyOn f v l S) :
    Tendsto (fun i => ∫ x, f i x * h x ∂μ) l (𝓝 (∫ x, v x * h x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := ∫ x, |h x| ∂μ
  have hC : 0 ≤ C := integral_nonneg fun x => abs_nonneg (h x)
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  filter_upwards [hf, (Metric.tendstoUniformlyOn_iff.mp hlim) _ hδ] with i hi hu
  rw [Real.dist_eq, ← integral_sub hi hv]
  have hb : |∫ x, f i x * h x - v x * h x ∂μ| ≤ (ε / (2 * (C + 1))) * C := by
    have hh' := norm_integral_le_of_norm_le
      (f := fun x => f i x * h x - v x * h x)
      (hh.abs.const_mul (ε / (2 * (C + 1)))) (Eventually.of_forall fun x => by
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hx : x ∈ S
        · have hd : |f i x - v x| ≤ ε / (2 * (C + 1)) := by
            simpa only [Real.dist_eq, abs_sub_comm] using (hu x hx).le
          exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        · have hz : h x = 0 := by
            by_contra hn
            exact hx (hs hn)
          simp only [hz, abs_zero, mul_zero, le_refl])
    simpa only [Real.norm_eq_abs, integral_const_mul] using hh'
  calc
    _ ≤ (ε / (2 * (C + 1))) * C := hb
    _ ≤ (ε / (2 * (C + 1))) * (C + 1) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end RicciFlow.Analysis.Integration.Measure
