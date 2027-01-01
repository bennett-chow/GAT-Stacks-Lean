/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! CN square-mean Gram errors control the aggregate absolute-mean error. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Finset
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
/-- The actual original gradient Gram entries, with k squared entries,
convert their separate square-mean bounds into the aggregate absolute-mean
bound. This uses positive compact volume and imposes no rank hypothesis. -/
theorem sum_integral_abs_gradient_gram_error_le_of_square_mean
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U K : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hK : IsCompact K) (hKU : K ⊆ U) {δ : ℝ} (hδ : 0 ≤ δ) :
    letI : MeasurableSpace M := borel M
    let μ := riemannianVolumeMeasure I M g
    0 < μ.real K →
    (∀ a b : Fin k, (∫ x in K,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂μ) ≤ δ ^ 2 * μ.real K) →
    (∑ a : Fin k, ∑ b : Fin k, ∫ x in K,
      |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
        ∂μ) ≤ ((k : ℝ) ^ 2 * δ) * μ.real K := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  dsimp only
  intro hpos hsquare
  have hh (a b : Fin k) : (∫ x in K,
      |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0|
      ∂μ) ≤ δ * μ.real K := by
    have hc := ((contMDiffOn_inner_gradFun g hU (hu a) (hu b)).continuousOn.mono hKU).sub
      (continuousOn_const (c := if a = b then (1 : ℝ) else 0))
    simpa only [Measure.real, Measure.restrict_apply_univ, Pi.sub_apply] using!
      integral_abs_le_mul_measureReal_of_integral_sq_le (μ.restrict K) _
        (hc.integrableOn_compact hK) ((hc.pow 2).integrableOn_compact hK)
        (by simpa only [Measure.real, Measure.restrict_apply_univ] using hpos) hδ
        (by simpa only [Measure.real, Measure.restrict_apply_univ, Pi.sub_apply] using! hsquare a b)
  calc
    _ ≤ ∑ a : Fin k, ∑ b : Fin k, δ * μ.real K :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hh a b))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
end DifferentialGeometry
