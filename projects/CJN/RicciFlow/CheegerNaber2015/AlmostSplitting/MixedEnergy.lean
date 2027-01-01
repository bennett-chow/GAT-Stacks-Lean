/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Polarization
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRealErrors

/-! Integrating the diagonal-direction polarization estimate on the actual splitting ball. -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Three scalar splittings and the pointwise differential relation between
them imply the original normalized squared mixed Gram bound. -/
theorem lintegral_mixed_gradient_sq_le_of_diagonal (g : SmoothRiemannianMetric I M)
    (u : Fin 3 → M → ℝ) (p : M) {r t : ℝ} (ht : t ≤ 1)
    (hu : ∀ i, IsComponentSplittingOnBall g (fun _ : Fin 1 => u i) p r t)
    (hrel : ∀ x ∈ riemannianBallOf g p r,
      let e := gradFun g (u 0) x + gradFun g (u 1) x - Real.sqrt 2 • gradFun g (u 2) x
      Real.sqrt (g.inner x e e) ≤ t) :
    (∫⁻ x, ENNReal.ofReal ((g.inner x (gradFun g (u 0) x) (gradFun g (u 1) x)) ^ 2)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ENNReal.ofReal (76 * t ^ 2) := by
  let A := riemannianBallOf g p r
  let ν := (riemannianVolumeMeasure I M g)[|A]
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (hu 0).mass_ne_zero (hu 0).mass_ne_top
  have hopen : IsOpen A := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  let E (i : Fin 3) (x : M) := (g.inner x (gradFun g (u i) x) (gradFun g (u i) x) - 1) ^ 2
  let F (i : Fin 3) (x : M) := ENNReal.ofReal (E i x)
  have hmeas (i : Fin 3) : AEMeasurable (F i) ν := by
    have hi : Integrable (E i) ν := by
      simpa only [E, ν, A, ite_true] using ((hu i).real_error_bounds.1 0 0).2.1
    exact ENNReal.measurable_ofReal.comp_aemeasurable hi.aemeasurable
  have hscalar (i : Fin 3) : (∫⁻ x, F i x ∂ν) ≤ ENNReal.ofReal (t ^ 2) := by
    simpa only [F, E, ν, A, ite_true] using ((hu i).gram 0 0).le
  have ht0 : 0 ≤ t := (hu 0).tolerance_pos.le
  let T := ENNReal.ofReal ((4 * t) ^ 2)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal 4 * (F 0 x + F 1 x + F 2 x + T) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ProbabilityTheory.ae_cond_mem hopen.measurableSet] with x hx
      have hbound (i : Fin 3) : Real.sqrt (normGradSqFun g (u i) x) ≤ 2 :=
        ((hu i).gradient 0 x hx).trans (by linarith)
      have h := sq_mixed_gram_le_diagonal_errors g x _ _ _ ht0 (hbound 0) (hbound 1) (hbound 2)
        (hrel x hx)
      change ENNReal.ofReal _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (E 0 x) +
        ENNReal.ofReal (E 1 x) + ENNReal.ofReal (E 2 x) + ENNReal.ofReal ((4 * t) ^ 2))
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
        ← ENNReal.ofReal_add (by dsimp [E]; positivity) (sq_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      exact ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal 4 * ((∫⁻ x, F 0 x ∂ν) + (∫⁻ x, F 1 x ∂ν) + (∫⁻ x, F 2 x ∂ν) + T) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ aemeasurable_const, lintegral_add_right' _ (hmeas 2),
        lintegral_add_right' _ (hmeas 1), lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (t ^ 2) + ENNReal.ofReal (t ^ 2) +
        ENNReal.ofReal (t ^ 2) + T) :=
      mul_le_mul' le_rfl (add_le_add_left (add_le_add (add_le_add (hscalar 0) (hscalar 1))
        (hscalar 2)) _)
    _ = _ := by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)]
      dsimp only [T]
      rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring

end DifferentialGeometry
