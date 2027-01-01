/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute

/-! Actual integrability and real error bounds from component splitting. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace MeasureTheory

private theorem component_gram_integrable_of_square_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {ε : ℝ} (hε : 0 ≤ ε)
    (h2 : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) < ENNReal.ofReal (ε ^ 2)) :
    Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, |f x| ∂μ) ≤ ε := by
  have hsq : AEStronglyMeasurable (fun x => f x ^ 2) μ :=
    (hf.aemeasurable.pow_const 2).aestronglyMeasurable
  have hnon : 0 ≤ᵐ[μ] fun x => f x ^ 2 := Eventually.of_forall fun x => sq_nonneg _
  have hfin : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≠ ⊤ := (h2.trans_le le_top).ne
  have hi2 : Integrable (fun x => f x ^ 2) μ :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hsq hnon).mp hfin
  have hi : Integrable f μ := by
    apply ((integrable_const (1 : ℝ)).add hi2).mono' hf
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  have hsquare : (∫ x, f x ^ 2 ∂μ) ≤ ε ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae hnon hsq]
    have h := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr h2.le
    simpa only [ENNReal.toReal_ofReal (sq_nonneg ε)] using h
  refine ⟨hi, hi2, ?_⟩
  simpa using integral_abs_le_mul_measureReal_of_integral_sq_le μ f hi hi2
    (by simp) hε (by simpa using hsquare)
end MeasureTheory

open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Component splitting supplies the actual real Gram and Hessian error bounds
used by the quantitative growth theorem, together with integrability. -/
theorem IsComponentSplittingOnBall.real_error_bounds
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε) :
    let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
    (∀ a b, Integrable (fun x =>
       g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ν ∧
      Integrable (fun x =>
       (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2) ν ∧
      (∫ x, |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
        if a = b then 1 else 0| ∂ν) ≤ ε) ∧
    ∀ a, Integrable (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) ν ∧
      r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g (u a) x) ∂ν) ≤ ε ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let ν := μ[|riemannianBallOf g o r]
  let : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.mass_ne_zero h.mass_ne_top
  have hball : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hmeas {f : M → ℝ} (hf : ContinuousOn f (riemannianBallOf g o r)) :
      AEStronglyMeasurable f ν := by
    exact (hf.aestronglyMeasurable hball.measurableSet).smul_measure
      (μ (riemannianBallOf g o r))⁻¹
  refine ⟨?_, ?_⟩
  · intro a b
    apply MeasureTheory.component_gram_integrable_of_square_bound
      (hmeas (((contMDiffOn_inner_gradFun g hball (h.smooth a) (h.smooth b)).continuousOn).sub
        continuousOn_const)) h.tolerance_pos.le (h.gram a b)
  · intro a
    let F : M → ℝ := fun x => normSq0S g x 2 (hessTensorAt g (u a) x)
    have hm : AEStronglyMeasurable F ν := hmeas fun x hx =>
      (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hball (h.smooth a) hx).continuousWithinAt
    have hn : 0 ≤ᵐ[ν] F := Eventually.of_forall fun x => normSq0S_nonneg g x 2 _
    have hrad : ENNReal.ofReal (r ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos h.radius_pos)).ne'
    have hprod : ENNReal.ofReal (r ^ 2) * (∫⁻ x, ENNReal.ofReal (F x) ∂ν) ≠ ⊤ :=
      ((h.hessian a).trans_le le_top).ne
    have hf : (∫⁻ x, ENNReal.ofReal (F x) ∂ν) ≠ ⊤ := by
      intro ht
      apply hprod
      rw [ht, ENNReal.mul_top hrad]
    refine ⟨(MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hm hn).mp hf, ?_⟩
    change r ^ 2 * (∫ x, F x ∂ν) ≤ ε ^ 2
    rw [integral_eq_lintegral_of_nonneg_ae hn hm]
    have hreal := (ENNReal.toReal_le_toReal hprod ENNReal.ofReal_ne_top).mpr (h.hessian a).le
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
      ENNReal.toReal_ofReal (sq_nonneg ε)] using hreal
end DifferentialGeometry
