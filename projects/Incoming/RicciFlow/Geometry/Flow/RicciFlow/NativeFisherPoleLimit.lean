/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogFisherTest

/-! # Sharp Fisher control by passage to the pole -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- The row, source and curvature do not depend on the stopping
parameter. The bound on the rescaled energy has no density constant. -/
def nativeFisherPoleLimitContract : Prop :=
  ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (s T m B : ℝ) (F R : Y → ℝ), s < T → Integrable R ν → (∀ x, -B ≤ R x) →
    (∀ b ∈ Ioo s T, Integrable F ν ∧
      (∫ x, F x ∂ν) + (∫ x, R x ∂ν) ≤ m / (2 * (b - s))) →
    Integrable F ν ∧
      (∫ x, F x ∂ν) + (∫ x, R x ∂ν) ≤ m / (2 * (T - s)) ∧
      (∫ x, F x ∂ν) ≤ m / (2 * (T - s)) + B ∧
      (T - s) * (∫ x, F x ∂ν) ≤ m / 2 + B * (T - s)

/-- Only the scalar right hand side changes when the stop tends
to T. No limiting metric or measure at time T occurs. -/
theorem native_fisher_pole_limit : nativeFisherPoleLimitContract := by
  intro Y _ ν _ s T m B F R hs hr hl h
  obtain ⟨b, hb, ht⟩ := exists_between hs
  have hT : Tendsto (fun u : ℝ => m / (2 * (u - s))) (𝓝[<] T)
      (𝓝 (m / (2 * (T - s)))) := by
    have he : 2 * (T - s) ≠ 0 := (mul_pos two_pos (sub_pos.mpr hs)).ne'
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const s)) he
  have hsharp : (∫ x, F x ∂ν) + (∫ x, R x ∂ν) ≤ m / (2 * (T - s)) := by
    refine ge_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu using (h u hu).2
  have hR : -B ≤ ∫ x, R x ∂ν := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono (integrable_const (-B)) hr hl)
  have hF : (∫ x, F x ∂ν) ≤ m / (2 * (T - s)) + B := by linarith only [hsharp, hR]
  refine ⟨(h b ⟨hb, ht⟩).1, hsharp, hF, ?_⟩
  have hq := sub_pos.mpr hs
  refine (mul_le_mul_of_nonneg_left hF hq.le).trans_eq ?_
  field_simp

end DifferentialGeometry.PDE.RicciFlow
end
