/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-!
# Exact Euclidean splitting maps

The coordinate functions of an orthonormal family split every positive-radius
Euclidean ball to every positive tolerance.
-/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Tensor0SBundle Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma grad_inner_euclidean (v x : E) :
    gradFun euclideanMetric (inner ℝ v) x = v := by
  apply (ext_inner_right ℝ (E := E))
  intro w
  have h := inner_gradFun euclideanMetric (inner ℝ v) x w
  rw [mfderiv_eq_fderiv] at h
  change @inner ℝ E _ (gradFun euclideanMetric (inner ℝ v) x) w =
    (fderiv ℝ (innerSL ℝ v) x) w at h
  simpa only [ContinuousLinearMap.fderiv, innerSL_apply_apply] using h

private lemma hess_linear_euclidean (L : E →L[ℝ] ℝ) (x : E) :
    hessTensorAt euclideanMetric L x = 0 := by
  have hs : scalarOnE (I := 𝓘(ℝ, E)) x L = L := by
    ext y
    simp [scalarOnE]
  have hc (i j : Fin (Module.finrank ℝ E)) :
      chartHessianTensor euclideanMetric x L i j x = 0 := by
    have hpart : partialDeriv j (L : E → ℝ) = fun _ => L (chartModelBasis E j) := by
      ext y
      simp only [partialDeriv, L.fderiv]
    simp only [chartHessianTensor_def, chartChristoffel_euclideanMetric, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, sub_zero, chartIteratedPartialDeriv, hs, hpart]
    simp [partialDeriv]
  ext v
  change hessFun euclideanMetric L x (v 0) (v 1) = 0
  simp only [hessFun_apply, hc, mul_zero, Finset.sum_const_zero]

omit [FiniteDimensional ℝ E] in
private lemma euclidean_ball_eq (o : E) {r : ℝ} (hr : 0 < r) :
    riemannianBallOf euclideanMetric o r = Metric.ball o r := by
  ext x
  change riemannianEDistOf (Geometry.standardEuclideanMetric E) o x <
    ENNReal.ofReal r ↔ dist x o < r
  rw [Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist,
    ENNReal.ofReal_lt_ofReal_iff hr, dist_comm]

/-- A family of linear Euclidean coordinates with the stated row and Gram bounds
is a splitting on every positive-radius ball. -/
theorem isComponentSplittingOnBall_euclidean_of_gram
    {k : ℕ} (v : Fin k → E) (o : E) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hn : ∀ a, ‖v a‖ ≤ 1 + ε)
    (hg : ∀ a b, (⟪v a, v b⟫_ℝ - if a = b then 1 else 0) ^ 2 < ε ^ 2) :
    IsComponentSplittingOnBall euclideanMetric (fun a => inner ℝ (v a)) o r ε := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hG (a b : Fin k) (x : E) :
      euclideanMetric.inner x (gradFun euclideanMetric (inner ℝ (v a)) x)
          (gradFun euclideanMetric (inner ℝ (v b)) x) = ⟪v a, v b⟫_ℝ := by
    rw [grad_inner_euclidean, grad_inner_euclidean]
    rfl
  have hpos : 0 < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) E euclideanMetric
  let U := riemannianBallOf euclideanMetric o r
  have hμ : μ U = volume (Metric.ball o r) := by
    dsimp only [μ, U]
    rw [riemannianVolumeMeasure_euclideanMetric, euclidean_ball_eq o hr]
  have hm0 : μ U ≠ 0 := hμ.symm ▸ (Metric.measure_ball_pos volume o hr).ne'
  have hmf : μ U ≠ ⊤ := hμ.symm ▸ measure_ball_lt_top.ne
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ U) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hm0 hmf
  refine ⟨hr, hε, hm0, hmf, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (innerSL ℝ (v a)).contDiff.contMDiff.contMDiffOn
  · intro a x _
    have hs := (innerSL ℝ (v a)).contDiff.contMDiff (n := ∞)
    change laplacian (LeviCivita euclideanMetric) euclideanMetric (innerSL ℝ (v a)) x = 0
    rw [lap_eq_hess_on euclideanMetric isOpen_univ hs.contMDiffOn (mem_univ x)]
    change metricTracePair0SAt euclideanMetric
      (hessTensorAt euclideanMetric (innerSL ℝ (v a)) x) = 0
    rw [hess_linear_euclidean]
    simp [metricTracePair0SAt, inner0S, MetricFiberData.inner]
  · intro a x _
    rw [hG, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact hn a
  · intro a b
    simp only [hG]
    change (∫⁻ _ : E, _ ∂(ProbabilityTheory.cond μ U)) < _
    simpa only [lintegral_const, measure_univ, mul_one] using
      ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mpr (hg a b))
  · intro a
    have hzero (x : E) :
        normSq0S euclideanMetric x 2 (hessTensorAt euclideanMetric (inner ℝ (v a)) x) = 0 := by
      change normSq0S euclideanMetric x 2 (hessTensorAt euclideanMetric (innerSL ℝ (v a)) x) = 0
      rw [hess_linear_euclidean]
      exact (normSq0S_eq_zero_iff _ _ _ _).mpr rfl
    simpa only [hzero, ENNReal.ofReal_zero, lintegral_zero, mul_zero] using hpos

/-- Inner products with an orthonormal family give a harmonic splitting on every
positive-radius ball with arbitrary positive tolerance. -/
theorem isComponentSplittingOnBall_euclidean_orthonormal
    {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) (o : E)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    IsComponentSplittingOnBall euclideanMetric (fun a => inner ℝ (v a)) o r ε := by
  apply isComponentSplittingOnBall_euclidean_of_gram v o hr hε
  · intro a
    simpa only [hv.norm_eq_one a] using (le_add_of_nonneg_right hε.le : 1 ≤ 1 + ε)
  · intro a b
    simpa only [orthonormal_iff_ite.mp hv, sub_self, zero_pow (by decide : 2 ≠ 0)] using
      sq_pos_of_pos hε

theorem gradient_inner_euclideanMetric (v x : E) :
    gradFun euclideanMetric (inner ℝ v) x = v :=
  grad_inner_euclidean v x

theorem hessTensorAt_euclideanMetric_linear (L : E →L[ℝ] ℝ) (x : E) :
    hessTensorAt euclideanMetric L x = 0 :=
  hess_linear_euclidean L x

end DifferentialGeometry
