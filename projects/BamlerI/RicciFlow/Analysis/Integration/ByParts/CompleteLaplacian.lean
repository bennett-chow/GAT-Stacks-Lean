/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompactFlux
import RicciFlow.Analysis.Integration.Integral.CutoffIntegrability
import RicciFlow.Geometry.Metric.Distance.CompleteBallCutoffs
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Absolute Laplacian integrability and zero total Laplacian -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An integrable lower majorant and integrable gradient norm establish absolute
integrability of the actual Laplacian and zero total Laplacian on a complete
manifold. No global signed integral is used before integrability is proved. -/
theorem integrable_laplacian_and_integral_eq_zero
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (o : M)
    {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hv : Integrable v (riemannianVolumeMeasure I M g)) (hv0 : ∀ x, 0 ≤ v x)
    (hlower : ∀ x, -v x ≤ laplacian (LeviCivita g) g u x)
    (hui : Integrable (fun x =>
      Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)))
      (riemannianVolumeMeasure I M g)) :
    Integrable (laplacian (LeviCivita g) g u) (riemannianVolumeMeasure I M g) ∧
    (∫ x, laplacian (LeviCivita g) g u x ∂riemannianVolumeMeasure I M g) = 0 ∧
    (∫ x, |laplacian (LeviCivita g) g u x| ∂riemannianVolumeMeasure I M g) ≤
      2 * ∫ x, v x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let G := ∫ x, Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)) ∂μ
  have hG : 0 ≤ G := integral_nonneg fun x => Real.sqrt_nonneg _
  obtain ⟨χ, hχ, hχc, hχl, hχlim, hχg⟩ :=
    RicciFlow.Geometry.Metric.exists_complete_reference_cutoff_sequence g hc o
  have hχm (j : ℕ) : AEStronglyMeasurable (χ j) μ :=
    (Sobolev.continuous_of_chart_locallyLipschitz (hχl j)).aestronglyMeasurable
  have hb (j : ℕ) := abs_integral_cutoff_laplacian_le g
    (by positivity : 0 ≤ ((j : ℝ) + 1)⁻¹) (hχl j) (hχc j)
    (fun x => (hχ j x).1) hu
    (fun x => by
      have hx := hχg g 1 zero_lt_one (fun _ _ => by rw [one_mul]) j x
      simpa only [one_mul] using hx) hui
  have hinv (j : ℕ) : ((j : ℝ) + 1)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hfi := Integral.integrable_of_lower_bound_and_cutoff_integrals
    (χ := χ) (C := G) (contMDiff_laplacian_leviCivita g hu).continuous.aestronglyMeasurable
    hv (Eventually.of_forall hv0) (Eventually.of_forall hlower) hχm
    (fun j => Eventually.of_forall (hχ j)) (fun j => (hb j).1)
    (Eventually.of_forall hχlim) (fun j =>
      (le_abs_self _).trans ((hb j).2.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hinv j) hG)))
  have hlim := Integral.integral_cutoff_tendsto hfi hχm
    (fun j => Eventually.of_forall (hχ j)) (Eventually.of_forall hχlim)
  have hlim0 : Tendsto (fun j => ∫ x, χ j x * laplacian (LeviCivita g) g u x ∂μ)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using (hb j).2)
    simpa only [one_div, zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const G
  have hz := tendsto_nhds_unique hlim hlim0
  exact ⟨hfi, hz, Integral.integral_abs_le_twice_lower_majorant hfi hv
    (Eventually.of_forall hv0) (Eventually.of_forall hlower) hz⟩

end RicciFlow.Analysis.Integration.ByParts
