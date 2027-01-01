/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarTailBoundaryFlux

/-! # Polynomial domination of the scalar-tail boundary flux

Source: `VolumeDichotomy02.tex`, §3, proof of `lem:tail`, after
`eq:scalar-cut`. Soliton normalization and the scalar gradient bound
turn the genuine radial flux into a cubic Gaussian moment.
-/
noncomputable section
open MeasureTheory Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold
namespace RicciFlow.VolumeDichotomy

private theorem contraction_polynomial_bound {u v q A : ℝ}
    (hv : 1 ≤ v) (hA : 0 ≤ A) (_hu : 0 ≤ u)
    (hq : q ^ 2 ≤ u) (hub : u ≤ A * v ^ 4) :
    |q| ≤ (A + 1) * v ^ 2 := by
  have hAA : A ≤ (A + 1)^2 := by nlinarith [sq_nonneg A]
  have hh := mul_le_mul_of_nonneg_right hAA (sq_nonneg (v ^ 2))
  have hpos : 0 ≤ (A + 1) * v ^ 2 := by positivity
  have hsq : q^2 ≤ ((A+1)*v^2)^2 := by nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) hpos).mp (by simpa only [sq_abs] using hsq)

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized-soliton scalar contraction has quadratic potential
growth wherever the scalar-scale gradient estimate holds. -/
theorem scalar_contraction_polynomial_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {A : ℝ} (hA : 0 ≤ A)
    (x : M) (hS : 0 ≤ metricScalarAt g x)
    (hgrad : normGradSqFun g (metricScalarAt g) x ≤ A * metricScalarAt g x ^ 3) :
    |g.inner x (gradientFun g f x) (gradientFun g (metricScalarAt g) x)| ≤
      (A + 1) * (1 + f x)^2 := by
  let S := metricScalarAt g x
  let F := normGradSqFun g f x
  let G := normGradSqFun g (metricScalarAt g) x
  have hF : 0 ≤ F := normGradSqFun_nonneg g f x
  have hG : 0 ≤ G := normGradSqFun_nonneg g (metricScalarAt g) x
  have hnorm : S + F = f x := hn.2.2 x
  have hf : 0 ≤ f x := by linarith
  have hSv : S ≤ 1 + f x := by linarith
  have hFv : F ≤ 1 + f x := by linarith
  have hGv : G ≤ A * (1 + f x)^3 := hgrad.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hSv 3) hA)
  have hprod : F * G ≤ A * (1 + f x)^4 := by
    have hh := mul_le_mul hFv hGv hG (by linarith : 0 ≤ 1 + f x)
    nlinarith
  have hc := Riemannian.abs_inner_le_sqrt_mul_sqrt g x
    (gradientFun g f x) (gradientFun g (metricScalarAt g) x)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
  simp only [mul_pow, sq_abs] at hsq
  change _ ≤ Real.sqrt F ^ 2 * Real.sqrt G ^ 2 at hsq
  rw [Real.sq_sqrt hF, Real.sq_sqrt hG] at hsq
  exact contraction_polynomial_bound (by linarith) hA (mul_nonneg hF hG) hsq hprod

/-- The actual coefficient of the scalar-tail divergence has cubic
potential growth in its radial contraction. Only the support jet bound is
used; no scalar derivative estimate is needed off the support. -/
theorem scalar_tail_flux_contraction_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (ξ : M → ℝ) (h : ℝ → ℝ)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hS : ∀ x, 0 ≤ metricScalarAt g x)
    (hξ : ∀ x, |ξ x| ≤ 1)
    (hh : ∀ x, |deriv h (metricScalarAt g x)| ≤ H)
    (hgrad : ∀ x, ξ x ≠ 0 → normGradSqFun g (metricScalarAt g) x ≤
      A * metricScalarAt g x ^ 3) (x : M) :
    |(ξ x * (metricScalarAt g x / 2) * deriv h (metricScalarAt g x)) *
      g.inner x (gradientFun g f x) (gradientFun g (metricScalarAt g) x)| ≤
        (H * (A+1)) * (1 + f x)^3 := by
  by_cases hz : ξ x = 0
  · simp only [hz, zero_mul, abs_zero]
    have hf : 0 ≤ f x := by
      have hn' := hn.2.2 x
      linarith [hS x, normGradSqFun_nonneg g f x]
    positivity
  have hc := scalar_contraction_polynomial_bound hn hA x (hS x) (hgrad x hz)
  have hf : 0 ≤ f x := by
    have hn' := hn.2.2 x
    linarith [hS x, normGradSqFun_nonneg g f x]
  have hSf : metricScalarAt g x / 2 ≤ 1 + f x := by
    have hn' := hn.2.2 x
    linarith [hS x, normGradSqFun_nonneg g f x]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hS x) (by norm_num))]
  have hb : |ξ x| * (metricScalarAt g x / 2) * |deriv h (metricScalarAt g x)| ≤
      (1 + f x) * H := by
    exact mul_le_mul ((mul_le_of_le_one_left (div_nonneg (hS x) (by norm_num))
      (hξ x)).trans hSf) (hh x) (abs_nonneg _) (by linarith)
  have ht := mul_le_mul hb hc (abs_nonneg _) (by positivity : 0 ≤ (1+f x)*H)
  nlinarith

/-- The actual scalar-tail boundary flux vanishes, with integrability of
all intermediate pairings derived from the cubic Gaussian moment. -/
theorem scalar_tail_boundary_flux_tendsto_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (ξ : C^∞⟮I, M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hS : ∀ x, 0 ≤ metricScalarAt g x)
    (hξ : ∀ x, |ξ x| ≤ 1)
    (hd : ∀ x, |deriv h (metricScalarAt g x)| ≤ H)
    (hgrad : ∀ x, ξ x ≠ 0 → normGradSqFun g (metricScalarAt g) x ≤
      A * metricScalarAt g x ^ 3)
    (T : ℝ)
    (hmoment : Integrable (fun x => (1 + f x) ^ 3 * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g)) :
    let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
    let b := fun x => ξ x * (S x / 2) * deriv h (S x)
    (∀ n, Integrable (fun x => scalarTailExteriorFlux g f S b n x *
      gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun n => ∫ x, scalarTailExteriorFlux g f S b n x *
      gaussianWeight (f : M → ℝ) T x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 0) := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let b := fun x => ξ x * (S x / 2) * deriv h (S x)
  change (∀ n, Integrable (fun x => scalarTailExteriorFlux g f S b n x *
      gaussianWeight (f : M → ℝ) T x) _) ∧ _
  have hic : Continuous (fun x => g.inner x (gradientFun g f x) (gradientFun g S x)) := by
    have heq : (fun x => g.inner x (gradientFun g f x) (gradientFun g S x)) =
        fun x => (weightedLaplacian g f (f*S) x - f x * weightedLaplacian g f S x -
          S x * weightedLaplacian g f f x) / 2 := by
      funext x
      have ht := weightedLaplacian_mul g f f S x
      simp only [Connection.gradient_eq_gradFun] at ⊢
      linarith
    rw [heq]
    exact (((weightedLaplacian_contMDiff g f (f*S)).continuous.sub
      (f.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f S).continuous)).sub
      (S.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f f).continuous)).div_const 2
  apply scalarTailExteriorFlux_tendsto_zero_of_polynomial_bound g f S b T 3
    (mul_nonneg hH (by positivity : 0 ≤ A+1))
  · exact (((ξ.contMDiff.continuous.mul (S.contMDiff.continuous.div_const 2)).mul
      ((contDiff_infty_iff_deriv.mp hh).2.continuous.comp S.contMDiff.continuous)).mul
      hic).measurable.aestronglyMeasurable
  · exact scalar_tail_flux_contraction_bound hn ξ h hA hH hS hξ hd hgrad
  · exact hmoment

end Geometry
end RicciFlow.VolumeDichotomy
