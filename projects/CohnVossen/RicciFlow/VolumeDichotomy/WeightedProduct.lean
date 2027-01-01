/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.GaussianAdjoint
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # The intrinsic weighted product-divergence identity

Source: `VolumeDichotomy02.tex`, §3, equation `eq:base-div`, reused in §4.
The multiplier is an arbitrary smooth function `b`, rather than only `h(S)`.
Both the calibration operator and the divergence are the actual intrinsic
operators for the same metric. This is a pointwise identity; it needs no
soliton equation, curvature estimate, compact support, or integral assumption.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The genuine divergence associated with density `exp(-f/T) dV_g`.
For positive `T` this is the manuscript's Gaussian weighted divergence.
The pointwise formula itself is algebraically meaningful for every real `T`. -/
def gaussianWeightedDivergence (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (T : ℝ) (X : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  divergence (LeviCivita g) X x - T⁻¹ * g.inner x (gradientFun g f x) (X x)

/-- The product density `b Q a + a(Δb + (1-2/T)⟨∇f,∇b⟩)`.
For `b=h(S)` the second summand expands to the manuscript's scalar density. -/
def weightedProductDensity (g : SmoothRiemannianMetric I M)
    (f a b : C^∞⟮I, M; ℝ⟯) (T : ℝ) (x : M) : ℝ :=
  b x * calibrationOperator g f a x + a x *
    (laplacian (LeviCivita g) g (b : M → ℝ) x +
      (1 - 2 / T) * g.inner x (gradientFun g f x) (gradientFun g b x))

/-- Exact intrinsic form of `eq:base-div`, for an arbitrary smooth multiplier.
The vector field on the right is the actual `a ∇b`, with the correct Gaussian
drift coefficient and sign. -/
theorem calibrationOperator_mul_sub_weightedProductDensity_eq_divergence
    (g : SmoothRiemannianMetric I M) (f a b : C^∞⟮I, M; ℝ⟯)
    (T : ℝ) (x : M) :
    calibrationOperator g f (b * a) x - weightedProductDensity g f a b T x =
      -2 * gaussianWeightedDivergence g f T
        ((a : M → ℝ) • fun y => gradientFun g b y) x := by
  have ha := a.contMDiff.mdifferentiable (by simp)
  have hb := b.contMDiff.mdifferentiable (by simp)
  have hga := (gradientFun_contMDiffAt g (a.contMDiff x)).mdifferentiableAt (by simp)
  have hgb := (gradientFun_contMDiffAt g (b.contMDiff x)).mdifferentiableAt (by simp)
  have hlap := laplacian_mul (LeviCivita g) g hb ha hgb hga
    ((hb x).smul_section hga) ((ha x).smul_section hgb)
  have hdiv := divergence_smul_gradientFun_pair (LeviCivita g) g (ha x) hgb
  rw [calibrationOperator_eq_intrinsic]
  dsimp only [weightedProductDensity, gaussianWeightedDivergence]
  rw [calibrationOperator_eq_intrinsic]
  change -laplacian (LeviCivita g) g (fun y => b y * a y) x +
      g.inner x (gradientFun g f x) (gradientFun g (fun y => b y * a y) x) +
      (1 - metricScalarAt g x) * (b x * a x) -
      (b x * (-laplacian (LeviCivita g) g (a : M → ℝ) x +
        g.inner x (gradientFun g f x) (gradientFun g a x) +
        (1 - metricScalarAt g x) * a x) + a x * _) = _
  rw [hlap, gradientFun_mul g (hb x) (ha x), hdiv]
  have hax : ((a : M → ℝ) • fun y => gradientFun g b y) x =
      a x • gradientFun g b x := rfl
  rw [hax]
  simp only [map_add, map_smul, smul_eq_mul, div_eq_mul_inv]
  rw [g.symm x (gradientFun g b x) (gradientFun g a x)]
  ring

/-- Composition specialization of `eq:base-div`. Taking `u` to be the scalar
curvature gives exactly `h' H_T + h'' |∇S|²` and the flux `a h' ∇S`. -/
theorem calibrationOperator_smooth_comp_product_eq_divergence
    (g : SmoothRiemannianMetric I M) (f a u : C^∞⟮I, M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (T : ℝ) (x : M) :
    let b : C^∞⟮I, M; ℝ⟯ := ⟨fun y => h (u y), hh.contMDiff.comp u.contMDiff⟩
    calibrationOperator g f (b * a) x -
      (h (u x) * calibrationOperator g f a x + a x *
        (deriv h (u x) * (laplacian (LeviCivita g) g (u : M → ℝ) x +
          (1 - 2 / T) * g.inner x (gradientFun g f x) (gradientFun g u x)) +
          deriv (deriv h) (u x) * g.inner x (gradientFun g u x) (gradientFun g u x))) =
      -2 * gaussianWeightedDivergence g f T
        ((fun y => a y * deriv h (u y)) • fun y => gradientFun g u y) x := by
  let b : C^∞⟮I, M; ℝ⟯ := ⟨fun y => h (u y), hh.contMDiff.comp u.contMDiff⟩
  have hdiff := hh.differentiable (by simp)
  have hdiff' := (contDiff_infty_iff_deriv.mp hh).2.differentiable (by simp)
  have hgrad (y : M) : gradientFun g b y = deriv h (u y) • gradientFun g u y :=
    gradientFun_comp g (hdiff (u y)) (u.contMDiff.mdifferentiableAt (by simp))
  have hlap : laplacian (LeviCivita g) g (b : M → ℝ) x =
      deriv h (u x) * laplacian (LeviCivita g) g (u : M → ℝ) x +
        deriv (deriv h) (u x) * g.inner x (gradientFun g u x) (gradientFun g u x) :=
    laplacian_comp (LeviCivita g) g hdiff (hdiff' (u x))
      (u.contMDiff.mdifferentiable (by simp))
      ((gradientFun_contMDiffAt g (u.contMDiff x)).mdifferentiableAt (by simp))
  have hflux : ((a : M → ℝ) • fun y => gradientFun g b y) =
      ((fun y => a y * deriv h (u y)) • fun y => gradientFun g u y) := by
    funext y
    change a y • gradientFun g b y = (a y * deriv h (u y)) • gradientFun g u y
    rw [hgrad, smul_smul]
  have hmain := calibrationOperator_mul_sub_weightedProductDensity_eq_divergence g f a b T x
  rw [hflux] at hmain
  change calibrationOperator g f (b * a) x - _ = _
  convert hmain using 1
  unfold weightedProductDensity
  rw [hlap, hgrad]
  simp only [map_smul, smul_eq_mul]
  rw [show b x = h (u x) from rfl]
  ring

end RicciFlow.VolumeDichotomy
