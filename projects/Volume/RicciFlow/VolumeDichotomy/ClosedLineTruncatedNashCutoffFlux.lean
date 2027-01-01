/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineTruncatedNashNormalization
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectorySupportedFluxCost
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryExtendedShellFlux

/-! # The actual unit-field flux with the physical Nash density

The height constant is chosen from the age band and the physical kernel cap,
before choosing a metric, trajectory field, inner cutoff or product support.
The right-hand side uses ordinary slice volume of the original extended-radius
shell. The ordinary spacetime version is the measure-theoretic shell theorem
in `ClosedLineTruncatedNashShellFlux`; no kernel reweighting is involved.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A numerical height chosen independently of the chart carrier pays the
literal cutoff flux on each slice. Compactness is required only for the
product of the cutoff and the truncated density. -/
theorem closedLine_truncated_nash_cutoff_flux_of_height_bound {α β U B : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B)
    (hbound : ∀ δ ρ z, ρ ∈ Icc α β → z ∈ Icc 0 U →
      |closedLineTruncatedNashDensity δ
        (closedLineFourDimensionalNashNormalization ρ) z| ≤ B) :
    ∀ (g : SmoothRiemannianMetric I M) (y k χ : M → ℝ) (R : M → ℝ≥0∞)
        (δ ρ C : ℝ) (r : ℝ≥0) (K : Set M),
        0 < δ → ρ ∈ Icc α β → Continuous k →
        ContMDiff I 𝓘(ℝ) ∞ y → ContMDiff I 𝓘(ℝ) ∞ χ →
        (∀ x, χ x ∈ Icc 0 1) →
        (∀ x, R x ≤ r → χ x = 0) → (∀ x, (2*r : ℝ≥0) ≤ R x → χ x = 1) →
        (∀ x, Real.sqrt (normGradSqFun g χ x) ≤ C/(r : ℝ)) →
        (∀ x, g.inner x (gradientFun g y x) (gradientFun g y x) = 1) →
        IsCompact K →
        Function.support (fun x => closedLineTruncatedNashDensity δ
          (closedLineFourDimensionalNashNormalization ρ) (k x) * χ x) ⊆ K →
        (∀ x ∈ K, k x ∈ Icc 0 U) →
        let F := fun x => closedLineTruncatedNashDensity δ
          (closedLineFourDimensionalNashNormalization ρ) (k x) *
            g.inner x (gradientFun g χ x) (gradientFun g y x)
        Integrable F (riemannianVolumeMeasure I M g) ∧
          |∫ x, F x ∂riemannianVolumeMeasure I M g| ≤
            B * ((C/(r : ℝ)) * (riemannianVolumeMeasure I M g).real
              (K ∩ {x | (r : ℝ≥0∞) < R x ∧ R x < (2*r : ℝ≥0)})) := by
  intro g y k χ R δ ρ C r K hδ hρ hk hy hχ hrange hzero hone hgrad hunit hK hsupp hcap F
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let v := fun x => closedLineTruncatedNashDensity δ
    (closedLineFourDimensionalNashNormalization ρ) (k x)
  have hρ₀ : 0 < ρ := hα.trans_le hρ.1
  have hv : Continuous v := (closedLineTruncatedNashDensity_contDiff
    (closedLineFourDimensionalNashNormalization_pos hρ₀) hδ).continuous.comp hk
  have hsupport : tsupport F ⊆ K :=
    (Closing.splittingTrajectory_weighted_gradient_support g y v χ hv).trans
      (closure_minimal hsupp hK.isClosed)
  have hFc : Continuous F :=
    hv.mul (WithBoundary.continuous_g_inner_gradFun_gradFun g hχ hy)
  have hi : Integrable F μ := hFc.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport F) hsupport)
  have hflux := Closing.splittingTrajectory_product_supported_flux_abs_le g y v χ hy hv hχ
    hK hsupp hunit hB (fun x hx => hbound δ ρ (k x) hρ (hcap x hx))
  have hfin : μ (K ∩ {x | (r : ℝ≥0∞) < R x ∧ R x < (2*r : ℝ≥0)}) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (hK.measure_lt_top (μ := μ))
  have hcost := Closing.splittingTrajectory_extended_radius_flux_of_finite_shell
    g R χ hχ hrange r hzero hone hgrad μ hK.isClosed.measurableSet hfin
  exact ⟨hi,hflux.trans (mul_le_mul_of_nonneg_left hcost.2 hB)⟩

/-- The literal cutoff flux has the ordinary shell cost, uniformly on a
strict age band and for every positive truncation scale. -/
theorem closedLine_truncated_nash_cutoff_flux_uniform_age_band {α β U : ℝ}
    (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : SmoothRiemannianMetric I M) (y k χ : M → ℝ) (R : M → ℝ≥0∞)
        (δ ρ C : ℝ) (r : ℝ≥0) (K : Set M),
        0 < δ → ρ ∈ Icc α β → Continuous k →
        ContMDiff I 𝓘(ℝ) ∞ y → ContMDiff I 𝓘(ℝ) ∞ χ →
        (∀ x, χ x ∈ Icc 0 1) →
        (∀ x, R x ≤ r → χ x = 0) → (∀ x, (2*r : ℝ≥0) ≤ R x → χ x = 1) →
        (∀ x, Real.sqrt (normGradSqFun g χ x) ≤ C/(r : ℝ)) →
        (∀ x, g.inner x (gradientFun g y x) (gradientFun g y x) = 1) →
        IsCompact K →
        Function.support (fun x => closedLineTruncatedNashDensity δ
          (closedLineFourDimensionalNashNormalization ρ) (k x) * χ x) ⊆ K →
        (∀ x ∈ K, k x ∈ Icc 0 U) →
        let F := fun x => closedLineTruncatedNashDensity δ
          (closedLineFourDimensionalNashNormalization ρ) (k x) *
            g.inner x (gradientFun g χ x) (gradientFun g y x)
        Integrable F (riemannianVolumeMeasure I M g) ∧
          |∫ x, F x ∂riemannianVolumeMeasure I M g| ≤
            B * ((C/(r : ℝ)) * (riemannianVolumeMeasure I M g).real
              (K ∩ {x | (r : ℝ≥0∞) < R x ∧ R x < (2*r : ℝ≥0)})) := by
  obtain ⟨B,hB,hbound⟩ := closedLine_truncated_nash_density_uniform_age_band
    (β := β) (M := U) hα
  exact ⟨B,hB,closedLine_truncated_nash_cutoff_flux_of_height_bound hα hB hbound⟩

end RicciFlow.VolumeDichotomy
