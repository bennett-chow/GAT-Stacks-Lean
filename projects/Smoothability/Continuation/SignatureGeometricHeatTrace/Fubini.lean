import Continuation.SignatureGeometricHeatTrace.Density
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Absolute integrability and termwise integration on the actual metric measure. -/
noncomputable section
open Manifold DifferentialGeometry Module.End MeasureTheory ENNReal
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace IndexTheory.Analysis

private theorem integrable_tsum_of_integral_norm {X J : Type*} [MeasurableSpace X] [Countable J]
    {μ : Measure X} {F : J → X → ℝ} (hF : ∀ i, Integrable (F i) μ)
    (hS : Summable fun i => ∫ x, ‖F i x‖ ∂μ) : Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨(AEMeasurable.tsum (fun i => (hF i).aemeasurable)).aestronglyMeasurable, ?_⟩
  have he (i : J) : ∫⁻ x, ‖F i x‖ₑ ∂μ = ‖∫ x, ‖F i x‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hF i).norm, coe_nnreal_eq]
    have hp : 0 ≤ (∫ x, |F i x| ∂μ) := integral_nonneg fun x => abs_nonneg (F i x)
    simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hp]
  change (∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ) < ⊤
  calc
    _ ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum (fun i => (hF i).aemeasurable.enorm)
    _ < ⊤ := by
      simp_rw [he]
      exact lt_top_iff_ne_top.mpr
        (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hS.abs))

variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev Mode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

private theorem countable_modes (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) : Countable (Mode g) := by
  have hc := (summable_twoFormHeat_weights g o ht).countable_support
  rw [Function.support_eq_univ (fun _ => Real.exp_ne_zero _)] at hc
  exact Set.countable_univ_iff.mp hc

/-- The original volume integral of the signed scalar density exists. -/
theorem integrable_twoFormStarHeatDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) :
    Integrable (twoFormStarHeatDensity g o t) (riemannianVolumeMeasure I M g) := by
  let _ : Countable (Mode g) := countable_modes g o ht
  exact integrable_tsum_of_integral_norm (hF := densityTerm_integrable g o t)
    (summable_integral_norm_starDensityTerm g o ht)

/-- The original scalar integrals, indexed by all modes and their multiplicities,
sum unconditionally to the integral of the full signed density. -/
theorem hasSum_integral_starDensityTerm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) :
    HasSum (fun i : Mode g => ∫ x, starDensityTerm g o t i x ∂riemannianVolumeMeasure I M g)
      (∫ x, twoFormStarHeatDensity g o t x ∂riemannianVolumeMeasure I M g) := by
  let _ : Countable (Mode g) := countable_modes g o ht
  exact hasSum_integral_of_summable_integral_norm (densityTerm_integrable g o t)
    (summable_integral_norm_starDensityTerm g o ht)

end IndexTheory.Analysis
