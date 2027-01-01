/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarTailExhaustion
import RicciFlow.VolumeDichotomy.ScalarTailBoundaryFlux
import RicciFlow.VolumeDichotomy.ScalarCompactTestAdjoint

/-! # The global Gaussian product-density identity

The compact adjoint identity and weighted flux integration remove the radial
cutoff before any estimate is made on the explicit density. In particular,
no global integrability assumption is imposed on `Q W`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ContDiff Manifold
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth local product-divergence identity passes to its actual Gaussian
transpose pairing. The sole flux assumption is integrability of its radial
contraction; its boundary limit is proved by dominated convergence. -/
theorem transposePairing_eq_integral_density_of_boundary_limit
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (W S b : C^∞⟮I, M; ℝ⟯) (D : M → ℝ) (T : ℝ)
    (hidentity : ∀ x, calibrationOperator g f W x = D x -
      2 * gaussianWeightedDivergence g f T
        (smoothSmul (b : M → ℝ) b.contMDiff (gradG g S)) x)
    (hW : Integrable (fun x => W x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g))
    (hfW : Integrable (fun x => f x * W x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g))
    (hSW : Integrable (fun x => metricScalarAt g x * W x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g))
    (hD : Integrable (fun x => D x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g))
    (hBi : ∀ n, Integrable (fun x => scalarTailExteriorFlux g f S (b : M → ℝ) n x *
      gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure I M g))
    (hBt : Tendsto (fun n => ∫ x, scalarTailExteriorFlux g f S (b : M → ℝ) n x *
      gaussianWeight (f : M → ℝ) T x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 0)) :
    transposePairing (riemannianVolumeMeasure I M g) (f : M → ℝ)
      (metricScalarAt g) (W : M → ℝ) T =
      ∫ x, D x * gaussianWeight (f : M → ℝ) T x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let X := smoothSmul (b : M → ℝ) b.contMDiff (gradG g S)
  apply transposePairing_eq_of_radial_density_exhaustion μ (f : M → ℝ)
    (metricScalarAt g) (W : M → ℝ) D T f.contMDiff.continuous.measurable
    hW hfW hSW hD
    (fun n => 2 * ∫ x, scalarTailExteriorFlux g f S (b : M → ℝ) n x *
      gaussianWeight (f : M → ℝ) T x ∂μ)
    (by simpa using hBt.const_mul 2)
  intro n
  let χ := scalarTailExteriorCutoff f n
  let φ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff T (n+1 : ℕ)
  have hχ : HasCompactSupport (χ : M → ℝ) := by
    have hc := gaussianRadialSmoothTest_compactSupport hn hdim gaussianExhaustionCutoff
      gaussianExhaustionCutoff.contDiff (fun _ hz => gaussianExhaustionCutoff_vanishes hz)
      0 (L := (n+1 : ℕ)) (by positivity)
    simpa [gaussianRadialSmoothTest, gaussianWeight, χ, scalarTailExteriorCutoff] using hc
  have hφ : HasCompactSupport (φ : M → ℝ) := hχ.mul_right
  obtain ⟨hdivi, hdiv⟩ := integral_cutoff_gaussianWeightedDivergence g f χ T X hχ (hBi n)
  obtain ⟨C, _, hC, _, _⟩ := gaussianExhaustionCutoff_bounds
  have hDi := (integral_radial_profile_tendsto μ (f : M → ℝ)
    (fun x => D x * gaussianWeight (f : M → ℝ) T x)
    f.contMDiff.continuous.measurable hD gaussianExhaustionCutoff
    (show ContDiff ℝ ∞ (gaussianExhaustionCutoff : ℝ → ℝ) from
      gaussianExhaustionCutoff.contDiff).continuous hC 0).1 n
  simp only [pow_zero, div_one] at hDi
  change Integrable (fun x => χ x * (D x * gaussianWeight (f : M → ℝ) T x)) μ at hDi
  have he (x : M) : calibrationOperator g f W x * φ x =
      χ x * (D x * gaussianWeight (f : M → ℝ) T x) -
      2 * (χ x * gaussianWeightedDivergence g f T X x *
        gaussianWeight (f : M → ℝ) T x) := by
    rw [hidentity]
    change (D x - 2 * gaussianWeightedDivergence g f T X x) *
      (χ x * gaussianWeight (f : M → ℝ) T x) = _
    ring
  calc
    _ = ∫ x, W x * calibrationAdjoint g f φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [calibrationAdjoint_gaussianRadialSmoothTest hn hdim]
    _ = ∫ x, calibrationOperator g f W x * φ x ∂μ :=
      (integral_calibrationOperator_mul_eq_of_test_compact g f W φ hφ).symm
    _ = (∫ x, χ x * (D x * gaussianWeight (f : M → ℝ) T x) ∂μ) -
        2 * (∫ x, χ x * gaussianWeightedDivergence g f T X x *
          gaussianWeight (f : M → ℝ) T x ∂μ) := by
      simp_rw [he]
      rw [integral_sub hDi (hdivi.const_mul 2), integral_const_mul]
    _ = _ := by
      rw [hdiv]
      simp only [mul_neg, sub_neg_eq_add]
      rfl

end RicciFlow.VolumeDichotomy
