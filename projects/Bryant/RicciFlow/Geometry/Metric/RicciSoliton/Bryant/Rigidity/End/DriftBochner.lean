/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Weighted Bochner on a steady gradient soliton

The library uses the drift weight `p` with `Ric + Hess p = 0` and `Δ_p = Δ − ∇p·∇`.
For the convention of the Bryant manuscript, `p` is the negative of the proper potential.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Squared norm of the gradient as a bundled smooth function. -/
def gradientEnergy (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨normGradSqFun g u, normGradSqFun_contMDiff g u.contMDiff⟩

/-- The directional derivative of a scalar gradient pairing, expressed as Hessians. -/
theorem derivative_gradient_pairing (g : SmoothRiemannianMetric I M)
    (u v : C^∞⟮I, M; ℝ⟯) (x : M) (Z : TangentSpace I x) :
    mvfderiv I (fun y => g.inner y (gradFun g u y) (gradFun g v y)) x Z =
      hessFun g u x Z (gradFun g v x) + hessFun g v x Z (gradFun g u x) := by
  have hg (a : C^∞⟮I, M; ℝ⟯) : MDiffAt (T% (fun y => gradFun g a y)) x := by
    simpa only [gradient_eq_gradFun] using
      (gradientFun_contMDiffAt g (a.contMDiff x)).mdifferentiableAt (by simp)
  rw [(LeviCivita_isMetricCompatible g).mvfderiv_inner Z (hg u) (hg v),
    hessFun_eq_cov_grad g u.contMDiff, hessFun_eq_cov_grad g v.contMDiff]
  rw [g.symm x (gradFun g u x)]

/-- At a drift-harmonic smooth function on a steady gradient soliton the two curvature
terms cancel exactly, leaving twice the squared Riemannian Hessian norm. -/
theorem steady_weightedBochner_harmonic (g : SmoothRiemannianMetric I M)
    (p u : C^∞⟮I, M; ℝ⟯) (hsol : gradientRicciSoliton g p 0)
    (hu : ∀ y, weightedLaplacian g p u y = 0) (x : M) :
    weightedLaplacian g p (gradientEnergy g u) x =
      2 * normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) u u.contMDiff x) := by
  let U := gradFun g u
  let P := gradFun g p
  have hL : (fun y => laplacian (metricCov g) g u y) =
      fun y => g.inner y (P y) (U y) := by
    funext y
    have h := hu y
    rw [weightedLaplacian_apply] at h
    exact (laplacian_levi_eq g u.contMDiff y).trans (sub_eq_zero.mp h)
  have hBo := laplacian_gradient_norm_sq_eq g u.contMDiff x
  simp only [gradient_eq_gradFun] at hBo
  rw [hL, metricRicciAt_apply_eq_ricciTensor] at hBo
  have hdu : g.inner x (U x) (gradFun g (fun y => g.inner y (P y) (U y)) x) =
      hessFun g p x (U x) (U x) + hessFun g u x (U x) (P x) := by
    rw [inner_gradFun_right]
    exact derivative_gradient_pairing g p u x (U x)
  have hdp : g.inner x (P x) (gradFun g (gradientEnergy g u) x) =
      hessFun g u x (P x) (U x) + hessFun g u x (P x) (U x) := by
    rw [inner_gradFun_right]
    exact derivative_gradient_pairing g u u x (P x)
  have hR := hsol x (U x) (U x)
  rw [zero_div, zero_mul] at hR
  have hsym := hessFun_symm_of_boundaryless g u.contMDiff x (P x) (U x)
  change laplacian (metricCov g) g (gradientEnergy g u) x =
    2 * _ + 2 * ricciTensor g x (U x) (U x) +
      2 * g.inner x (U x) (gradFun g (fun y => g.inner y (P y) (U y)) x) at hBo
  rw [hdu] at hBo
  have hbridge : ΔG g (gradientEnergy g u) x =
      laplacian (metricCov g) g (gradientEnergy g u) x :=
    (laplacian_levi_eq g (gradientEnergy g u).contMDiff x).symm
  rw [weightedLaplacian_apply, hbridge,
    show gradFun g p x = P x from rfl, hdp]
  linarith only [hBo, hR, hsym]

/-- Hilbert–Schmidt control of the Hessian on arbitrary tangent vectors, in the actual
Riemannian metric and without a chart-dependent constant. -/
theorem abs_hessian_le_metric_norm (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯)
    (x : M) (v w : TangentSpace I x) :
    |hessFun g u x v w| ≤
      Real.sqrt (normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) u u.contMDiff x)) *
        (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have h := abs_apply_le_sqrt_normSq0S g x 2 e he
    (hessianSec (metricCov g) (metricCov_smooth g) u u.contMDiff x) (vec2 (I := I) v w)
  rw [hessianSec_metricCov_eq_hessFun g u.contMDiff, Fin.prod_univ_two] at h
  exact h

private theorem bochner_square_bound {a t k e v h : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) (he : 0 ≤ e) (hv : 0 ≤ v)
    (hcs : |h| ≤ Real.sqrt k * (Real.sqrt e * Real.sqrt v)) :
    (t - 8 * e) * v ≤ a ^ 2 * (2 * k) + v * t + 8 * a * h := by
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hcs).1 ha
  have hsq := sq_nonneg (a * Real.sqrt k - 2 * (Real.sqrt e * Real.sqrt v))
  have h₁ : (a * Real.sqrt k) ^ 2 = a ^ 2 * k := by rw [mul_pow, Real.sq_sqrt hk]
  have h₂ : (Real.sqrt e * Real.sqrt v) ^ 2 = e * v := by
    rw [mul_pow, Real.sq_sqrt he, Real.sq_sqrt hv]
  nlinarith only [hm, hsq, h₁, h₂]

/-- The cutoff Bochner inequality. The coefficient 8 accounts for the mixed gradient
term when completing the square in the Hessian. -/
theorem weightedLaplacian_cutoff_gradientEnergy_ge (g : SmoothRiemannianMetric I M)
    (p u ψ : C^∞⟮I, M; ℝ⟯) (hsol : gradientRicciSoliton g p 0)
    (hu : ∀ y, weightedLaplacian g p u y = 0) (x : M) (hψ : 0 ≤ ψ x) :
    (weightedLaplacian g p (ψ * ψ) x - 8 * normGradSqFun g ψ x) * normGradSqFun g u x ≤
      weightedLaplacian g p ((ψ * ψ) * gradientEnergy g u) x := by
  let U := gradFun g u x
  let P := gradFun g ψ x
  have hgrad : gradFun g (ψ * ψ : C^∞⟮I, M; ℝ⟯) x = (2 * ψ x) • P := by
    change gradientFun g (fun y => ψ y * ψ y) x = (2 * ψ x) • gradientFun g ψ x
    exact gradientFun_mul_self g ((ψ.contMDiff x).mdifferentiableAt (by simp))
  have hD : g.inner x P (gradFun g (gradientEnergy g u) x) = 2 * hessFun g u x P U := by
    rw [inner_gradFun_right]
    exact (derivative_gradient_pairing g u u x P).trans (two_mul _).symm
  have hcs := abs_hessian_le_metric_norm g u x P U
  have h := bochner_square_bound (t := weightedLaplacian g p (ψ * ψ) x) hψ
    (normSq0S_nonneg g x 2 _) (normGradSqFun_nonneg g ψ x) (normGradSqFun_nonneg g u x) hcs
  rw [weightedLaplacian_mul g p (ψ * ψ) (gradientEnergy g u),
    steady_weightedBochner_harmonic g p u hsol hu, hgrad,
    map_smul, smul_apply, smul_eq_mul, hD]
  change _ ≤ (ψ x * ψ x) * _ + normGradSqFun g u x * _ + _
  linarith only [h]

end BryantBlueprint
