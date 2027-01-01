/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarTailFluxGrowth
import RicciFlow.VolumeDichotomy.WeightedProduct

/-! # Absolute integrability of the actual scalar-tail flux divergence

Source: `VolumeDichotomy02.tex`, §3, `eq:scalar-cut`. Pointwise derivative
bounds on the scalar and scalar cutoff imply absolute integrability of
the true Gaussian divergence. No bound on the glued weight operator is
assumed.
-/
noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 1000000 in
-- The bundled coefficient expansion requires additional definitional reduction.
/-- Explicit divergence of the scalar-tail flux; the coefficient is tied
to the actual scalar expression by `hc`. -/
theorem scalar_tail_divergence_expansion
    (g : SmoothRiemannianMetric I M) (f S ξ c : C^∞⟮I, M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hc : ∀ x, c x = ξ x * (S x / 2) * deriv h (S x)) (T : ℝ) (x : M) :
    gaussianWeightedDivergence g f T ((c : M → ℝ) • fun y => gradientFun g S y) x =
      (ξ x * (S x / 2) * deriv h (S x)) * laplacian (LeviCivita g) g (S : M → ℝ) x +
      (ξ x * deriv h (S x) / 2 + ξ x * (S x / 2) * deriv (deriv h) (S x)) *
        normGradSqFun g S x +
      (S x / 2 * deriv h (S x)) * g.inner x (gradientFun g ξ x) (gradientFun g S x) -
      T⁻¹ * (ξ x * (S x / 2) * deriv h (S x)) *
        g.inner x (gradientFun g f x) (gradientFun g S x) := by
  have hd : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  let d : C^∞⟮I, M; ℝ⟯ := ⟨fun y => deriv h (S y), hd.contMDiff.comp S.contMDiff⟩
  let a : C^∞⟮I, M; ℝ⟯ := (1 / 2 : ℝ) • (ξ * S)
  have hcmap : c = a * d := by
    ext y
    exact (hc y).trans (by
      change _ = (1/2) * (ξ y * S y) * deriv h (S y)
      ring)
  have hgd : gradientFun g d x = deriv (deriv h) (S x) • gradientFun g S x :=
    gradientFun_comp g (hd.differentiable (by simp) (S x))
      (S.contMDiff.mdifferentiableAt (by simp))
  have hga : gradientFun g a x = (1/2 : ℝ) •
      (S x • gradientFun g ξ x + ξ x • gradientFun g S x) := by
    change gradientFun g (fun y => (1/2 : ℝ) * (ξ y * S y)) x = _
    change gradientFun g (fun y => (1/2 : ℝ) * (ξ * S) y) x = _
    rw [gradientFun_mul g mdifferentiableAt_const
      ((ξ * S).contMDiff.mdifferentiableAt (by simp)), gradientFun_const, smul_zero, add_zero]
    change (1/2 : ℝ) • gradientFun g (fun y => ξ y * S y) x = _
    rw [gradientFun_mul g (ξ.contMDiff.mdifferentiableAt (by simp))
      (S.contMDiff.mdifferentiableAt (by simp))]
    module
  have hgc := gradientFun_mul (x := x) g (a.contMDiff.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp))
  have hdiv := divergence_smul_gradientFun_pair (LeviCivita g) g
    (c.contMDiff.mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g (S.contMDiff x)).mdifferentiableAt (by simp))
  unfold gaussianWeightedDivergence
  rw [hdiv]
  change c x * laplacian (LeviCivita g) g (S : M → ℝ) x +
    g.inner x (gradientFun g c x) (gradientFun g S x) -
    T⁻¹ * g.inner x (gradientFun g f x) (c x • gradientFun g S x) = _
  rw [hcmap]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply] at ⊢
  change a x * d x * laplacian (LeviCivita g) g (S : M → ℝ) x +
    g.inner x (gradientFun g (fun y => a y*d y) x) (gradientFun g S x) -
    T⁻¹ * g.inner x (gradientFun g f x) ((a x*d x) • gradientFun g S x) = _
  rw [hgc, hga, hgd]
  simp only [map_add, map_smul, smul_apply, smul_eq_mul, normGradSqFun_def,
    Connection.gradient_eq_gradFun, add_apply]
  dsimp [a, d]
  ring

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private theorem flux_density_polynomial_bound {v K H t c₁ c₂ c₃ c₄ L G q z : ℝ}
    (hv : 1 ≤ v) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hc₁ : |c₁| ≤ H * v) (hc₂ : |c₂| ≤ H) (hc₃ : |c₃| ≤ H * v) (hc₄ : |c₄| ≤ H * v)
    (hL : |L| ≤ K * v ^ 2) (hG0 : 0 ≤ G) (hG : G ≤ K * v ^ 3)
    (hq : |q| ≤ K * v ^ 3) (hz : |z| ≤ (K + 1) * v ^ 2) :
    |c₁ * L + c₂ * G + c₃ * G + c₄ * q - t * c₁ * z| ≤
      (4 * H * K + |t| * H * (K + 1)) * v ^ 4 := by
  have hv0 : 0 ≤ v := by linarith
  have hv34 : v ^ 3 ≤ v ^ 4 := pow_le_pow_right₀ hv (by omega)
  have h₁ : |c₁ * L| ≤ H * K * v ^ 4 := by
    rw [abs_mul]
    have ht := mul_le_mul hc₁ hL (abs_nonneg _) (mul_nonneg hH hv0)
    have ht' := mul_le_mul_of_nonneg_left hv34 (mul_nonneg hH hK)
    nlinarith
  have h₂ : |c₂ * G| ≤ H * K * v ^ 4 := by
    rw [abs_mul, abs_of_nonneg hG0]
    have ht := mul_le_mul hc₂ hG hG0 hH
    have ht' := mul_le_mul_of_nonneg_left hv34 (mul_nonneg hH hK)
    nlinarith
  have h₃ : |c₃ * G| ≤ H * K * v ^ 4 := by
    rw [abs_mul, abs_of_nonneg hG0]
    have ht := mul_le_mul hc₃ hG hG0 (mul_nonneg hH hv0)
    nlinarith
  have h₄ : |c₄ * q| ≤ H * K * v ^ 4 := by
    rw [abs_mul]
    have ht := mul_le_mul hc₄ hq (abs_nonneg _) (mul_nonneg hH hv0)
    nlinarith
  have h₅ : |t * c₁ * z| ≤ |t| * H * (K + 1) * v ^ 4 := by
    rw [abs_mul, abs_mul]
    have ht := mul_le_mul hc₁ hz (abs_nonneg _) (mul_nonneg hH hv0)
    have htm := mul_le_mul_of_nonneg_left ht (abs_nonneg t)
    have ht' := mul_le_mul_of_nonneg_left hv34
      (show 0 ≤ |t| * H * (K + 1) by positivity)
    nlinarith
  have ha := abs_sub (c₁ * L + c₂ * G + c₃ * G + c₄ * q) (t * c₁ * z)
  have hb := abs_add_le (c₁ * L + c₂ * G + c₃ * G) (c₄ * q)
  have hc := abs_add_le (c₁ * L + c₂ * G) (c₃ * G)
  have hd := abs_add_le (c₁ * L) (c₂ * G)
  nlinarith

private theorem flux_coefficient_bound {ξ s d v H : ℝ}
    (hs : 0 ≤ s) (hsv : s ≤ v) (_hH : 0 ≤ H)
    (hξ : |ξ| ≤ 1) (hd : |d| ≤ H) : |ξ * (s/2) * d| ≤ H * v := by
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hs (by norm_num))]
  have hfirst : |ξ| * (s/2) ≤ v :=
    (mul_le_of_le_one_left (div_nonneg hs (by norm_num)) hξ).trans (by linarith)
  have hh := mul_le_mul hfirst hd (abs_nonneg _) (hs.trans hsv)
  nlinarith

/-- Polynomial domination of the actual divergence, from local scalar
jets and the cutoff-gradient pairing alone. -/
theorem scalar_tail_divergence_polynomial_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (ξ c : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hc : ∀ x, c x = ξ x * (metricScalarAt g x / 2) * deriv h (metricScalarAt g x))
    {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hS : ∀ x, 0 ≤ metricScalarAt g x) (hξ : ∀ x, |ξ x| ≤ 1)
    (hd : ∀ x, |deriv h (metricScalarAt g x)| ≤ H)
    (hdd : ∀ x, |deriv (deriv h) (metricScalarAt g x)| ≤ H)
    (hgrad : ∀ x, ξ x ≠ 0 → normGradSqFun g (metricScalarAt g) x ≤ K * metricScalarAt g x ^ 3)
    (hlap : ∀ x, ξ x ≠ 0 →
      |laplacian (LeviCivita g) g (metricScalarAt g) x| ≤ K * (1 + f x) ^ 2)
    (hcutGrad : ∀ x, |g.inner x (gradientFun g ξ x) (gradientFun g (metricScalarAt g) x)| ≤
      K * (1 + f x) ^ 3) (T : ℝ) (x : M) :
    |gaussianWeightedDivergence g f T
      ((c : M → ℝ) • fun y => gradientFun g (metricScalarAt g) y) x| ≤
      (4 * H * K + |T⁻¹| * H * (K + 1)) * (1 + f x) ^ 4 := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have hn' := hn.2.2 x
  have hf : 0 ≤ f x := by linarith [hS x, normGradSqFun_nonneg g f x]
  have hsv : metricScalarAt g x ≤ 1 + f x := by
    linarith [normGradSqFun_nonneg g f x]
  have hcoef := flux_coefficient_bound (hS x) hsv hH (hξ x) (hd x)
  have hcoef' := flux_coefficient_bound (hS x) hsv hH (hξ x) (hdd x)
  have hcoefCut := flux_coefficient_bound (hS x) hsv hH (show |(1:ℝ)| ≤ 1 by norm_num) (hd x)
  simp only [one_mul] at hcoefCut
  have hcoef2 : |ξ x * deriv h (S x) / 2| ≤ H := by
    simp only [S, ContMDiffMap.coeFn_mk]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), abs_mul]
    have ht := mul_le_mul (hξ x) (hd x) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith
  have he := scalar_tail_divergence_expansion g f S ξ c h hh hc T x
  simp only [S, ContMDiffMap.coeFn_mk] at he
  rw [he]
  by_cases hz : ξ x = 0
  · simp only [hz, zero_mul, mul_zero, zero_div, add_zero, zero_add, sub_zero]
    have ht := mul_le_mul hcoefCut (hcutGrad x) (abs_nonneg _)
      (mul_nonneg hH (by linarith : 0 ≤ 1 + f x))
    rw [abs_mul]
    have ht' : 0 ≤ |T⁻¹| * H * (K + 1) := by positivity
    have hv4 : 0 ≤ (1 + f x) ^ 4 := by positivity
    have hpos := mul_nonneg ht' hv4
    have hposHK := mul_nonneg (mul_nonneg hH hK) hv4
    nlinarith
  · have hG := (hgrad x hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hS x) hsv 3) hK)
    have hinner := scalar_contraction_polynomial_bound hn hK x (hS x) (hgrad x hz)
    have ht := flux_density_polynomial_bound (by linarith : 1 ≤ 1 + f x) hK hH
      hcoef hcoef2 hcoef' hcoefCut (hlap x hz)
      (normGradSqFun_nonneg g (metricScalarAt g) x) hG (hcutGrad x) hinner (t := T⁻¹)
    convert ht using 1
    dsimp [S]
    congr 1
    ring

omit [SigmaCompactSpace M] in
private theorem continuous_inner_gradients (g : SmoothRiemannianMetric I M)
    (f u v : C^∞⟮I, M; ℝ⟯) :
    Continuous (fun x => g.inner x (gradientFun g u x) (gradientFun g v x)) := by
  have heq : (fun x => g.inner x (gradientFun g u x) (gradientFun g v x)) =
      fun x => (weightedLaplacian g f (u * v) x - u x * weightedLaplacian g f v x -
        v x * weightedLaplacian g f u x) / 2 := by
    funext x
    have ht := weightedLaplacian_mul g f u v x
    simp only [Connection.gradient_eq_gradFun] at ⊢
    linarith
  rw [heq]
  exact (((weightedLaplacian_contMDiff g f (u * v)).continuous.sub
    (u.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f v).continuous)).sub
    (v.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f u).continuous)).div_const 2

omit [SigmaCompactSpace M] in
private theorem continuous_gradient_flux_divergence (g : SmoothRiemannianMetric I M)
    (f S c : C^∞⟮I, M; ℝ⟯) (T : ℝ) :
    Continuous (gaussianWeightedDivergence g f T
      ((c : M → ℝ) • fun y => gradientFun g S y)) := by
  have hlap : (fun x => laplacian (LeviCivita g) g (S : M → ℝ) x) =
      fun x => weightedLaplacian g f S x +
        g.inner x (gradientFun g f x) (gradientFun g S x) := by
    funext x
    rw [laplacian_levi_eq g S.contMDiff, weightedLaplacian_apply]
    simp only [Connection.gradient_eq_gradFun]
    change ΔG g S x = ΔG g S x - _ + _
    ring
  have hlapc : Continuous (fun x => laplacian (LeviCivita g) g (S : M → ℝ) x) := by
    rw [hlap]
    exact (weightedLaplacian_contMDiff g f S).continuous.add (continuous_inner_gradients g f f S)
  have heq : gaussianWeightedDivergence g f T
      ((c : M → ℝ) • fun y => gradientFun g S y) =
      fun x => c x * laplacian (LeviCivita g) g (S : M → ℝ) x +
        g.inner x (gradientFun g c x) (gradientFun g S x) -
        T⁻¹ * c x * g.inner x (gradientFun g f x) (gradientFun g S x) := by
    funext x
    have hdiv := divergence_smul_gradientFun_pair (LeviCivita g) g
      (c.contMDiff.mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt g (S.contMDiff x)).mdifferentiableAt (by simp))
    unfold gaussianWeightedDivergence
    rw [hdiv]
    change _ - T⁻¹ * g.inner x (gradientFun g f x) (c x • gradientFun g S x) = _
    simp only [map_smul, smul_eq_mul]
    ring
  rw [heq]
  exact ((c.contMDiff.continuous.mul hlapc).add (continuous_inner_gradients g f c S)).sub
    ((continuous_const.mul c.contMDiff.continuous).mul (continuous_inner_gradients g f f S))

/-- Absolute Gaussian integrability of the actual localized scalar-tail
divergence, from scalar jets and the genuine cutoff-gradient estimate. -/
theorem integrable_scalar_tail_divergence
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (ξ c : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hc : ∀ x, c x = ξ x * (metricScalarAt g x / 2) * deriv h (metricScalarAt g x))
    {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hS : ∀ x, 0 ≤ metricScalarAt g x) (hξ : ∀ x, |ξ x| ≤ 1)
    (hd : ∀ x, |deriv h (metricScalarAt g x)| ≤ H)
    (hdd : ∀ x, |deriv (deriv h) (metricScalarAt g x)| ≤ H)
    (hgrad : ∀ x, ξ x ≠ 0 → normGradSqFun g (metricScalarAt g) x ≤ K * metricScalarAt g x ^ 3)
    (hlap : ∀ x, ξ x ≠ 0 →
      |laplacian (LeviCivita g) g (metricScalarAt g) x| ≤ K * (1 + f x) ^ 2)
    (hcutGrad : ∀ x, |g.inner x (gradientFun g ξ x) (gradientFun g (metricScalarAt g) x)| ≤
      K * (1 + f x) ^ 3) (T : ℝ)
    (hmoment : Integrable (fun x => (1 + f x) ^ 4 * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => gaussianWeightedDivergence g f T
      ((c : M → ℝ) • fun y => gradientFun g (metricScalarAt g) y) x *
        gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure I M g) := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have hw : Measurable (gaussianWeight (f : M → ℝ) T) :=
    Real.measurable_exp.comp (f.contMDiff.continuous.measurable.neg.div_const T)
  apply (hmoment.const_mul (4 * H * K + |T⁻¹| * H * (K + 1))).mono'
    ((continuous_gradient_flux_divergence g f S c T).measurable.aestronglyMeasurable.mul
      hw.aestronglyMeasurable)
  filter_upwards with x
  change |gaussianWeightedDivergence g f T
      ((c : M → ℝ) • fun y => gradientFun g (metricScalarAt g) y) x *
        gaussianWeight (f : M → ℝ) T x| ≤ _
  rw [abs_mul, abs_of_pos (show 0 < gaussianWeight (f : M → ℝ) T x from Real.exp_pos _)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (scalar_tail_divergence_polynomial_bound hn ξ c h hh hc hK hH hS hξ hd hdd
      hgrad hlap hcutGrad T x)
    (show 0 ≤ gaussianWeight (f : M → ℝ) T x from (Real.exp_pos _).le)

end RicciFlow.VolumeDichotomy
