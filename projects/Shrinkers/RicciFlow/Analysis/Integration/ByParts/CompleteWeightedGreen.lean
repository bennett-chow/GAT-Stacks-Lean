/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.WeightedFlux
import RicciFlow.Analysis.Integration.ByParts.WeakCutoffGreen
import RicciFlow.Analysis.Integration.Integral.CutoffIntegrability
import RicciFlow.Geometry.Metric.Distance.CompleteBallCutoffs
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Complete weighted first Green identity -/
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

/-- The first Green identity on a complete manifold for a bounded smooth weight
with bounded gradient. Absolute integrability is established before the identity;
only the solution gradient norm and Laplacian are required to be integrable. -/
theorem complete_weighted_green
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (o : M)
    {u h : M → ℝ} {H G : ℝ} (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hhH : ∀ x, |h x| ≤ H)
    (hhG : ∀ x, g.inner x (gradientFun g h x) (gradientFun g h x) ≤ G ^ 2)
    (hΔ : Integrable (laplacian (LeviCivita g) g u) (riemannianVolumeMeasure I M g))
    (hui : Integrable (fun x =>
      Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)))
      (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => h x * laplacian (LeviCivita g) g u x) μ ∧
    Integrable (fun x => g.inner x (gradientFun g h x) (gradientFun g u x)) μ ∧
    (∫ x, h x * laplacian (LeviCivita g) g u x ∂μ) =
      -(∫ x, g.inner x (gradientFun g h x) (gradientFun g u x) ∂μ) := by
  let μ := riemannianVolumeMeasure I M g
  have hhi := hΔ.bdd_mul hh.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hhH x)
  have hpi : Integrable (fun x =>
      g.inner x (gradientFun g h x) (gradientFun g u x)) μ := by
    have hi := (integrable_weighted_gradient_pairing_and_bound g hG zero_le_one
      (h := fun _ => (1 : ℝ)) aestronglyMeasurable_const
      (fun _ => by simp) hhG hui).1
    simpa only [one_mul] using hi
  obtain ⟨χ, hχ, hχc, hχl, hχlim, hχg⟩ :=
    RicciFlow.Geometry.Metric.exists_complete_reference_cutoff_sequence g hc o
  have hχm (j : ℕ) : AEStronglyMeasurable (χ j) μ :=
    (Sobolev.continuous_of_chart_locallyLipschitz (hχl j)).aestronglyMeasurable
  have hlim₁ := Integral.integral_cutoff_tendsto hhi hχm
    (fun j => Eventually.of_forall (hχ j)) (Eventually.of_forall hχlim)
  have hlim₂ := Integral.integral_cutoff_tendsto hpi hχm
    (fun j => Eventually.of_forall (hχ j)) (Eventually.of_forall hχlim)
  have hb (j : ℕ) := integrable_weighted_gradient_pairing_and_bound g
    (by positivity : 0 ≤ ((j : ℝ) + 1)⁻¹) hH hh.continuous.aestronglyMeasurable hhH
    (χ := χ j) (fun x => by
      have hx := hχg g 1 zero_lt_one (fun _ _ => by rw [one_mul]) j x
      simpa only [one_mul] using hx) hui
  have hlim₃ : Tendsto (fun j => ∫ x,
      h x * g.inner x (gradientFun g (χ j) x) (gradientFun g u x) ∂μ)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using (hb j).2)
    simpa only [one_div, mul_zero, zero_mul] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul H).mul_const
        (∫ x, Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)) ∂μ)
  have he (j : ℕ) := (weak_cutoff_weighted_green g (hχl j) (hχc j) hh hu).2.2.2
  have hlim := hlim₂.neg.sub hlim₃
  have hsame : (fun j => ∫ x, χ j x * (h x * laplacian (LeviCivita g) g u x) ∂μ) =
      (fun j => -(∫ x, χ j x * g.inner x (gradientFun g h x) (gradientFun g u x) ∂μ) -
        ∫ x, h x * g.inner x (gradientFun g (χ j) x) (gradientFun g u x) ∂μ) := by
    funext j
    simpa only [mul_assoc] using he j
  rw [hsame] at hlim₁
  exact ⟨hhi, hpi, by simpa only [sub_zero] using tendsto_nhds_unique hlim₁ hlim⟩

end RicciFlow.Analysis.Integration.ByParts
