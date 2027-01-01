/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatL1

/-! # Physical measures for a fixed terminal pole -/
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
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- The representative of the physical density class defines a measure. -/
def nativeRowMeasure (μ : Measure U) (k : Lp ℝ 2 μ) : Measure U :=
  μ.withDensity fun x => ENNReal.ofReal (k x)

/-- One family of probabilities chosen before the two clocks and datum. -/
def nativeFixedPoleHeat (a T : ℝ) (ν : ℝ → Measure U)
    (P : ℝ → ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ) : Prop :=
  (∀ r ∈ Ico a T, IsProbabilityMeasure (ν r)) ∧
  ∀ v ∈ Ico a T, ∀ w ∈ Ioo v T, ∀ f : U →ᵇ ℝ,
    (∫ x, P v w f x ∂ν w) = ∫ x, f x ∂ν v

/-- Density evaluation agrees with physical integration. The cap gives
integrability even for unbounded physical L¹ tests. -/
def nativeRowMeasureContract (μ : Measure U) {G X : Type*} [MetricSpace X] (i : G → X) : Prop :=
  ∀ (K q : ℝ) (F : G → (U →ᵇ ℝ) → ℝ) (k : X → Lp ℝ 2 μ),
    nativeHeatRowFamily μ i K q F k → ∀ z,
      let ν := nativeRowMeasure μ (k z)
      IsProbabilityMeasure ν ∧ ν ≪ μ ∧ ν ≤ ENNReal.ofReal K • μ ∧
      (∀ f : U → ℝ, (∫ x, f x ∂ν) = nativeRowEval μ k f z) ∧
      ∀ f : U → ℝ, Integrable f μ → Integrable f ν

omit [BorelSpace U] in
/-- The physical measure depends only on the single L² class chosen for the pole. -/
theorem native_row_measure (μ : Measure U) [IsFiniteMeasure μ]
    {G X : Type*} [MetricSpace X] (i : G → X) : nativeRowMeasureContract μ i := by
  intro K q F k h z
  have hp : 0 ≤ᵐ[μ] (k z : U → ℝ) := (h.1 z).1.mono fun _ hx => hx.1
  have hi : Integrable (k z) μ := (Lp.memLp _).integrable (by norm_num)
  have hc : nativeRowMeasure μ (k z) ≤ ENNReal.ofReal K • μ := by
    rw [← withDensity_const]
    exact withDensity_mono ((h.1 z).1.mono fun _ hx => ENNReal.ofReal_le_ofReal hx.2)
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _, hc, ?_,
    fun f hf => (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hc⟩
  · rw [nativeRowMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hp, (h.1 z).2.1, ENNReal.ofReal_one]
  intro f
  rw [nativeRowMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

end DifferentialGeometry.PDE.RicciFlow
end
