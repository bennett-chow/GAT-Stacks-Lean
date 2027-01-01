/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.InnerProductSpace.ExteriorProjection
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.ProjectionLimit
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Exterior norms supply residual-length convergence for the canonical projection reduction. -/
noncomputable section

namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- Actual base and augmented wedge norms supply the residual-length premise in
the mixed/Gram reduction. Degenerate frames are allowed at every index. -/
theorem tendsto_projection_norm_and_length_errors_zero_of_exterior_norms
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)] [∀ i x, FiniteDimensional ℝ (E i x)]
    (μ : ∀ i, Measure (X i)) {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, ∀ᵐ x ∂μ i, ‖w i x‖ ≤ B)
    (hm : ∀ i a, AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i))
    (hG : ∀ i a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i))
    (hmzero : ∀ a, Tendsto
      (fun i => ∫⁻ x, ENNReal.ofReal |inner ℝ (u i x a) (w i x)| ∂μ i) atTop (𝓝 0))
    (hGzero : ∀ a b, Tendsto
      (fun i => ∫⁻ x, ENNReal.ofReal
        |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0))
    (hbase : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ n (u i x)‖ - 1| ∂μ i) atTop (𝓝 0))
    (hfull : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ (n + 1) (Fin.cons (w i x) (u i x))‖ - 1| ∂μ i)
        atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      ‖(Submodule.span ℝ (Set.range (u i x))).starProjection (w i x)‖ ∂μ i)
      atTop (𝓝 0) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖w i x‖ - 1| ∂μ i) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖w i x‖ ^ 2 - 1| ∂μ i) atTop (𝓝 0) := by
  classical
  apply tendsto_projection_norm_and_length_errors_zero μ u w hB hw hm hG hmzero hGzero
  have hbase_m (i : ℕ) : AEMeasurable
      (fun x => ENNReal.ofReal |‖exteriorPower.ιMulti ℝ n (u i x)‖ - 1|) (μ i) := by
    have hgram : AEMeasurable (fun x => Matrix.gram ℝ (u i x)) (μ i) := by
      apply AEMeasurable.of_eval
      intro a
      apply AEMeasurable.of_eval
      intro b
      exact hG i a b
    have hdet : AEMeasurable (fun x => (Matrix.gram ℝ (u i x)).det) (μ i) :=
      continuous_id.matrix_det.measurable.comp_aemeasurable hgram
    have hnorm (x : X i) : ‖exteriorPower.ιMulti ℝ n (u i x)‖ =
        Real.sqrt (Matrix.gram ℝ (u i x)).det := by
      rw [← exteriorPower.inner_ιMulti_self, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    simp_rw [hnorm]
    exact ((Real.continuous_sqrt.measurable.comp_aemeasurable hdet).sub_const 1).abs.ennreal_ofReal
  have hb (i : ℕ) : (∫⁻ x, ENNReal.ofReal
      |‖w i x - (Submodule.span ℝ (Set.range (u i x))).starProjection (w i x)‖ - 1| ∂μ i) ≤
      (∫⁻ x, ENNReal.ofReal
        |‖exteriorPower.ιMulti ℝ (n + 1) (Fin.cons (w i x) (u i x))‖ - 1| ∂μ i) +
      ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal
        |‖exteriorPower.ιMulti ℝ n (u i x)‖ - 1| ∂μ i := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right' _ ((hbase_m i).const_mul _)]
    apply lintegral_mono_ae
    filter_upwards [hw i] with x hx
    rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (abs_nonneg _)
      (mul_nonneg hB (abs_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    exact (exteriorPower.abs_norm_sub_starProjection_sub_one_le_exterior_errors
      (u i x) (w i x)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => (∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ (n + 1) (Fin.cons (w i x) (u i x))‖ - 1| ∂μ i) +
      ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal
        |‖exteriorPower.ιMulti ℝ n (u i x)‖ - 1| ∂μ i) atTop (𝓝 0) from by
      simpa only [mul_zero, add_zero] using
        hfull.add (ENNReal.Tendsto.const_mul hbase (Or.inr ENNReal.ofReal_ne_top)))
    (fun _ => bot_le) hb

end MeasureTheory
