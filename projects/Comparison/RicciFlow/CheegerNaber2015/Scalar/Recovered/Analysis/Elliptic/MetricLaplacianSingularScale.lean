/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalLaplacianMetricScaling
import RicciFlow.MeasureTheory.VariationSingularScaleRescaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Singular-scale rescaling from actual metric Laplacian test identities. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- When the actual weight functions agree locally, native Laplacians for
the original and blown-up metrics have singular scales related by the actual
radius factor. Their measures and weighted volumes are not assumed proportional. -/
theorem variationSingularScale_eq_div_of_metric_laplacian_scaling
    {J : Type*} (g : SmoothRiemannianMetric I M) (o : M)
    {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (δ : ℝ)
    (f h : J → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hfh : ∀ j, EqOn (h j) (f j) U)
    (hB : ∀ r : ℝ, 0 ≤ r → r < R → riemannianBallOf g o r ⊆ U)
    (σ τ : J → SignedMeasure M)
    (hσ : ∀ j, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f j x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ j) :
    let g' := scaleMetric ((a⁻¹) ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) g;
    (∀ j, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, h j x * ΔG g' φ x ∂riemannianVolumeMeasure I M g') = ∫ᵛ x, φ x ∂<•τ j) →
    variationSingularScale (riemannianBallOf g' o) (fun j => (τ j).variation)
      (fun j => (riemannianVolumeMeasure I M g').withDensity
        (fun x => ENNReal.ofReal (h j x))) δ (R / a) =
      variationSingularScale (riemannianBallOf g o) (fun j => (σ j).variation)
        (fun j => (riemannianVolumeMeasure I M g).withDensity
          (fun x => ENNReal.ofReal (f j x))) δ R / a := by
  let c := (a⁻¹) ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr ha)
  let g' := scaleMetric c hc g
  let μ := riemannianVolumeMeasure I M g
  let d : ℝ := (a⁻¹) ^ Module.finrank ℝ E
  have hd : 0 < d := pow_pos (inv_pos.mpr ha) _
  have hsqrt : Real.sqrt c = a⁻¹ := Real.sqrt_sq (inv_nonneg.mpr ha.le)
  have hinv : c⁻¹ = a ^ 2 := by simp only [c, inv_pow, inv_inv]
  dsimp only
  intro hτ
  have hball (r : ℝ) : riemannianBallOf g' o r = riemannianBallOf g o (a * r) := by
    have hh := riemannianBallOf_scaleMetric c hc g o (a * r)
    rw [hsqrt, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hh
    exact hh
  have hvol : riemannianVolumeMeasure I M g' = ENNReal.ofReal d • μ := by
    have hh := volume_scaleMetric c hc g
    simpa only [g', d, μ, hsqrt, ENNReal.ofReal_pow (inv_nonneg.mpr ha.le)] using hh
  have hmeas (r : ℝ) : MeasurableSet (riemannianBallOf g o r) :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o)
      continuous_const).measurableSet
  have hmass (r : ℝ) (hr : 0 ≤ r) (hrR : r < R / a) (j : J) :
      ((riemannianVolumeMeasure I M g').withDensity
        (fun x => ENNReal.ofReal (h j x))) (riemannianBallOf g' o r) =
      ENNReal.ofReal d * (μ.withDensity (fun x => ENNReal.ofReal (f j x)))
        (riemannianBallOf g o (a * r)) := by
    rw [hvol, withDensity_smul_measure, Measure.smul_apply, smul_eq_mul, hball]
    congr 1
    simp only [withDensity_apply _ (hmeas (a * r))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hmeas (a * r))] with x hx
    rw [hfh j (hB (a * r) (mul_nonneg ha.le hr)
      (by simpa only [mul_comm] using (lt_div_iff₀ ha).1 hrR) hx)]
  have hvar (r : ℝ) (hr : 0 ≤ r) (hrR : r < R / a) (j : J) :
      (τ j).variation (riemannianBallOf g' o r) =
      ENNReal.ofReal d * (ENNReal.ofReal (a ^ 2) *
        (σ j).variation (riemannianBallOf g o (a * r))) := by
    have hh := signedMeasure_restrict_smul_of_metric_scaling
      g hc (f j) (h j) hU (hfh j) (hσ j) (hτ j)
    simp only [hsqrt, hinv] at hh
    change (τ j).restrict U = (d * a ^ 2) • (σ j).restrict U at hh
    have he := congrArg (fun s : SignedMeasure M =>
      s.variation (riemannianBallOf g o (a * r))) hh
    have hn : (‖d * a ^ 2‖₊ : ℝ≥0∞) = ENNReal.ofReal (d * a ^ 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hd.le (sq_nonneg a))]
    rw [hball]
    simpa only [VectorMeasure.variation_restrict hU.measurableSet,
      VectorMeasure.variation_smul, Measure.smul_apply, Measure.restrict_apply (hmeas _),
      Set.inter_eq_left.mpr (hB (a * r) (mul_nonneg ha.le hr)
        (by simpa only [mul_comm] using (lt_div_iff₀ ha).1 hrR)),
      ENNReal.smul_def, smul_eq_mul, hn, ENNReal.ofReal_mul hd.le, mul_assoc] using he
  have heq (r : ℝ) (hr : 0 ≤ r) (hrR : r < R / a) (j : J) :
      ENNReal.ofReal (r ^ 2) * (τ j).variation (riemannianBallOf g' o r) ≤
        ENNReal.ofReal δ * ((riemannianVolumeMeasure I M g').withDensity
          (fun x => ENNReal.ofReal (h j x))) (riemannianBallOf g' o r) ↔
      ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (a ^ 2) • (σ j).variation)
          (riemannianBallOf g o (a * r)) ≤
        ENNReal.ofReal δ * (μ.withDensity (fun x => ENNReal.ofReal (f j x)))
          (riemannianBallOf g o (a * r)) := by
    rw [hvar r hr hrR j, hmass r hr hrR j, Measure.smul_apply, smul_eq_mul,
      mul_left_comm (ENNReal.ofReal (r ^ 2)) (ENNReal.ofReal d),
      mul_left_comm (ENNReal.ofReal δ) (ENNReal.ofReal d)]
    exact ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hd)
      ENNReal.ofReal_ne_top
  have hscale : variationSingularScale (riemannianBallOf g' o)
      (fun j => (τ j).variation) (fun j => (riemannianVolumeMeasure I M g').withDensity
        (fun x => ENNReal.ofReal (h j x))) δ (R / a) =
      variationSingularScale (fun r => riemannianBallOf g o (a * r))
        (fun j => ENNReal.ofReal (a ^ 2) • (σ j).variation)
        (fun j => μ.withDensity (fun x => ENNReal.ofReal (f j x))) δ (R / a) := by
    unfold variationSingularScale
    congr 1
    ext s
    constructor
    · rintro ⟨hs, hh⟩
      exact ⟨hs, fun r hsr hrR j => (heq r (hs.trans hsr) hrR j).mp (hh r hsr hrR j)⟩
    · rintro ⟨hs, hh⟩
      exact ⟨hs, fun r hsr hrR j => (heq r (hs.trans hsr) hrR j).mpr (hh r hsr hrR j)⟩
  exact hscale.trans (variationSingularScale_rescale_radius
    (riemannianBallOf g o) (fun j => (σ j).variation)
    (fun j => μ.withDensity (fun x => ENNReal.ofReal (f j x))) δ hR ha)
end DifferentialGeometry
