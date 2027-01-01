/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompletedEdge
import RicciFlow.Analysis.IncomingFiniteComparison

/-! # Trace windows and finite comparison on physical rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {U : Type*} [MeasurableSpace U]

/-- A single joint estimate controls the entire closed lag window.
The endpoint potential need not be chosen coherently across windows. -/
def nativeTraceWindowContract (T n B ε : ℝ) (ν : ℝ → Measure U) (τ : ℝ → U → ℝ) : Prop :=
  let A := fun q => ∫ x, τ (T - q) x ∂ν (T - q)
  0 < ε → ε ≤ 1 → (∃ E, nativeJointTraceBound (T - ε) T n B ν E τ) →
    (∀ q ∈ Ioo 0 ε, 0 ≤ A q) →
      IntegrableOn A (Icc (ε ^ 2) ε) ∧
      (∫ q in Icc (ε ^ 2) ε, A q) ≤ n * ε + B * ε ^ 2 / 2

/-- Reflect the entire proper action interval before discarding the
nonnegative action between lags zero and ε². -/
theorem native_trace_window (T n B ε : ℝ) (ν : ℝ → Measure U) (τ : ℝ → U → ℝ) :
    nativeTraceWindowContract T n B ε ν τ := by
  unfold nativeTraceWindowContract
  intro A he _ h hp
  obtain ⟨E, hE⟩ := h
  let a := fun r => ∫ x, τ r x ∂ν r
  have hs : T - ε ≤ T := sub_le_self _ he.le
  have hi : IntervalIntegrable a volume (T - ε) T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).mpr hE.2.2.1
  have hj : IntervalIntegrable A volume 0 ε := by
    simpa only [sub_sub_cancel, sub_self] using (hi.comp_sub_left T).symm
  have hk := (intervalIntegrable_iff_integrableOn_Ioo_of_le he.le).mp hj
  have hu : (∫ q in Ioo 0 ε, A q) ≤ n * ε + B * ε ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le he.le]
    change (∫ q in (0 : ℝ)..ε, a (T - q)) ≤ _
    rw [intervalIntegral.integral_comp_sub_left, sub_zero,
      intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
    simpa only [sub_sub_cancel] using hE.2.2.2.2.2.2
  have hsub : Ioo (ε ^ 2) ε ⊆ Ioo 0 ε := Ioo_subset_Ioo (sq_nonneg _) le_rfl
  refine ⟨?_, ?_⟩
  · exact (integrableOn_Icc_iff_integrableOn_Ioo (by finiteness) (by finiteness)).mpr
      (hk.mono_set hsub)
  rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  exact (setIntegral_mono_set hk ((ae_restrict_mem measurableSet_Ioo).mono hp)
    (Eventually.of_forall hsub)).trans hu

end DifferentialGeometry.PDE.RicciFlow
end
