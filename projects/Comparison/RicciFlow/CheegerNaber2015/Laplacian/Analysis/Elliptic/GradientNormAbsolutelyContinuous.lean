/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CriticalMeasure
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.WeightedEnergyDerivatives
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormSingularSupport

/-! Scalar harmonic-gradient Laplacians have no critical or singular charge. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original scalar harmonic-gradient correction measure gives zero mass to
its actual critical set. Neither critical-set nullity nor Hessian vanishing is assumed. -/
theorem measure_critical_set_eq_zero_of_harmonic_gradient_identity
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ))
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
            ∂riemannianVolumeMeasure I M g) : ν {x | normGradSqFun g u x = 0} = 0 := by
  apply measure_zero_set_eq_zero_of_sqrt_laplacian_identity g
    (normGradSqFun_contMDiff g hu) (normGradSqFun_nonneg g u) κ hν
  · exact fun K hK => (integrableOn_weighted_gradient_energy_derivatives_of_harmonic
      g hu hharm hκ hRic hK).1
  · exact fun K hK => (integrableOn_weighted_gradient_energy_derivatives_of_harmonic
      g hu hharm hκ hRic hK).2

/-- The actual native Lebesgue singular part of a scalar harmonic-gradient
Laplacian correction measure vanishes. -/
theorem singularPart_gradient_norm_eq_zero_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ))
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
            ∂riemannianVolumeMeasure I M g) :
    ν.singularPart (riemannianVolumeMeasure I M g) = 0 := by
  let Z := {x | normGradSqFun g u x = 0}
  have hZ : IsClosed Z := isClosed_eq (normGradSqFun_contMDiff g hu).continuous continuous_const
  have hcrit := measure_critical_set_eq_zero_of_harmonic_gradient_identity g hu hharm hκ hRic hν
  have hfront : (ν.singularPart (riemannianVolumeMeasure I M g)) (frontier Z) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ ≤ ν (frontier Z) := Measure.singularPart_le ν _ _
      _ ≤ ν Z := measure_mono hZ.frontier_subset
      _ = 0 := hcrit
  have hcompl := singularPart_gradient_norm_compl_critical_frontier_eq_zero g hu κ hν
  apply Measure.measure_univ_eq_zero.mp
  simpa only [Z, union_compl_self] using measure_union_null hfront hcompl

/-- The correction measure is constructed from the original harmonic function;
its distribution identity, zero critical charge, and absolute continuity all hold
for that same measure. -/
theorem exists_absolutelyContinuous_measure_laplacian_gradient_norm_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ)) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ν ≪ riemannianVolumeMeasure I M g ∧ ν {x | normGradSqFun g u x = 0} = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
          ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
            κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
              ∂riemannianVolumeMeasure I M g := by
  obtain ⟨ν, hνr, hνf, hν⟩ := exists_regular_measure_laplacian_gradient_norm_of_harmonic
    g hu hharm hκ hRic
  let : ν.Regular := hνr
  let : IsFiniteMeasureOnCompacts ν := hνf
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine ⟨ν, hνr, hνf, ?_,
    measure_critical_set_eq_zero_of_harmonic_gradient_identity g hu hharm hκ hRic hν, hν⟩
  exact (Measure.singularPart_eq_zero ν _).mp
    (singularPart_gradient_norm_eq_zero_of_harmonic g hu hharm hκ hRic hν)

end DifferentialGeometry
