/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityChartEnergyUniform
import RicciFlow.VolumeDichotomy.RegularityChartVolume

/-! # Actual local gradient energy controls ordinary chart energy -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ E)) → ℝ)

/-- Both the physical compact set and the finite cost precede all times and
all smooth scalar slices. The reference volume is fixed while G evolves. -/
theorem exists_compact_chart_derivative_integral_bound
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b)
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {Ω : Set EuStd}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' (extChartAt 𝓘(ℝ, E) α).target) :
    ∃ C : Set M, IsCompact C ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ t ∈ Icc a b, ∀ u : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
        (∫⁻ z in Ω, ENNReal.ofReal
          (‖fderiv ℝ (fun y : EuStd => scalarOnE (I := 𝓘(ℝ, E)) α u
            ((toEuclidean (E := E)).symm y)) z‖^2)) ≤
          A * ∫⁻ y in C, ENNReal.ofReal (normGradSqFun (G t) u y)
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) M R := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) M R) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts R
  obtain ⟨C, hC, _, A, hA, hvol⟩ := exists_compact_chart_energy_transfer R α hΩ hΩc hΩs
  obtain ⟨B, hB, hder⟩ := exists_compact_chart_derivative_energy_bound hG α hΩc hΩs
  refine ⟨C, hC, ENNReal.ofReal B*A, by finiteness, ?_⟩
  intro t ht u hu
  have he : Continuous (normGradSqFun (G t) u) := normGradSqFun_continuous (G t) hu
  have hv := hvol (normGradSqFun (G t) u) he.measurable
    (ContinuousOn.integrableOn_compact hC he.continuousOn) (normGradSqFun_nonneg (G t) u)
  calc
    _ ≤ ∫⁻ z in Ω, ENNReal.ofReal B * ENNReal.ofReal
        (normGradSqFun (G t) u
          ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hΩ] with z hz
      rw [← ENNReal.ofReal_mul hB.le]
      exact ENNReal.ofReal_le_ofReal (hder t ht z (subset_closure hz) u hu)
    _ = ENNReal.ofReal B * ∫⁻ z in Ω, ENNReal.ofReal
        (normGradSqFun (G t) u
          ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * (A * ∫⁻ y in C,
        ENNReal.ofReal (normGradSqFun (G t) u y)
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M R) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end RicciFlow.VolumeDichotomy
