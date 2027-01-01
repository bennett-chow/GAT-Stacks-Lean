/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarBaseDensity
import RicciFlow.VolumeDichotomy.LocalizedScalarCut

/-! # The actual scalar-base product and its native flux

Source: `VolumeDichotomy02.tex`, §3, equation `eq:scalar-cut`.
This is a pointwise identity with the actual scalar curvature and the actual
half-scalar weight. No integrability or boundary decay is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The true scalar curvature as a bundled smooth function. -/
def scalarCurvatureMap (g : SmoothRiemannianMetric I M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨metricScalarAt g, metricScalar_smooth g⟩

/-- A smooth multiplier applied to the true scalar curvature. -/
def scalarMultiplierField (g : SmoothRiemannianMetric I M)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => h (metricScalarAt g x), hh.contMDiff.comp (metricScalar_smooth g)⟩

omit [I.Boundaryless] in
@[simp] theorem scalarCurvatureMap_coe (g : SmoothRiemannianMetric I M) :
    (scalarCurvatureMap g : M → ℝ) = metricScalarAt g := rfl

omit [I.Boundaryless] in
@[simp] theorem scalarMultiplierField_apply (g : SmoothRiemannianMetric I M)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (x : M) :
    scalarMultiplierField g h hh x = h (metricScalarAt g x) := rfl

/-- The coefficient of the localized true scalar gradient flux. -/
def scalarTailFluxCoefficient (g : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) : C^∞⟮I, M; ℝ⟯ :=
  (ξ * halfScalarWeight g) *
    scalarMultiplierField g (deriv h) (contDiff_infty_iff_deriv.mp hh).2

/-- The actual glued scalar-base weight of `eq:scalar-cut`. -/
def gluedScalarBaseWeight (g : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) : C^∞⟮I, M; ℝ⟯ :=
  ξ * (scalarMultiplierField g h hh * halfScalarWeight g) + (1 - ξ)

omit [I.Boundaryless] in
private theorem scalarMultiplierField_gradient
    (g : SmoothRiemannianMetric I M) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (x : M) :
    gradientFun g (scalarMultiplierField g h hh) x =
      deriv h (metricScalarAt g x) • gradientFun g (scalarCurvatureMap g) x :=
  gradientFun_comp g (hh.differentiable (by simp) _)
    ((metricScalar_smooth g).mdifferentiableAt (by simp))

/-- The generic product density specializes to the manuscript's scalar density. -/
theorem weightedProductDensity_scalarMultiplierField
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (T : ℝ) (x : M) :
    weightedProductDensity g f (halfScalarWeight g) (scalarMultiplierField g h hh) T x =
      scalarWeightDensity g f h T x := by
  have hl := laplacian_comp (LeviCivita g) g
    (hh.differentiable (by simp))
    ((contDiff_infty_iff_deriv.mp hh).2.differentiable (by simp) _)
    ((metricScalar_smooth g).mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (metricScalar_smooth g x)).mdifferentiableAt (by simp))
  unfold weightedProductDensity
  rw [scalarMultiplierField_gradient]
  change h (metricScalarAt g x) * calibrationOperator g f (halfScalarWeight g) x +
    halfScalarWeight g x * (laplacian (LeviCivita g) g
      (fun y => h (metricScalarAt g y)) x + _) = _
  rw [hl, halfScalarWeight_apply]
  simp only [map_smul, smul_eq_mul]
  unfold scalarWeightDensity scalarWeightH normGradSqFun
  rw [scalarCurvatureMap_coe]
  have hg : gradientFun g (metricScalarAt g) x = gradFun g (metricScalarAt g) x := by
    unfold gradientFun gradFun
    congr 1
  rw [hg]
  ring

/-- The localized scalar-base identity with its genuine native scalar flux.
The divergence remains explicit until a separately justified exhaustion. -/
theorem calibrationOperator_gluedScalarBaseWeight
    (g : SmoothRiemannianMetric I M) (f ξ : C^∞⟮I, M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (T : ℝ) (x : M) :
    calibrationOperator g f (gluedScalarBaseWeight g ξ h hh) x =
      scalarBaseDensity g f ξ h T x - 2 * gaussianWeightedDivergence g f T
        (smoothSmul (scalarTailFluxCoefficient g ξ h hh : M → ℝ)
          (scalarTailFluxCoefficient g ξ h hh).contMDiff (gradG g (scalarCurvatureMap g))) x := by
  have hp := calibrationOperator_localized_weightedProductDensity g f ξ
    (halfScalarWeight g) (scalarMultiplierField g h hh) T x
  rw [weightedProductDensity_scalarMultiplierField] at hp
  have hgrad : gradientFun g (halfScalarWeight g) x =
      (1 / 2 : ℝ) • gradientFun g (scalarCurvatureMap g) x := by
    exact gradientFun_const_smul g (1 / 2 : ℝ)
      ((metricScalar_smooth g).mdifferentiableAt (by simp))
  have hflux : (((ξ * halfScalarWeight g : C^∞⟮I, M; ℝ⟯) : M → ℝ) •
      fun y => gradientFun g (scalarMultiplierField g h hh) y) =
      (smoothSmul (scalarTailFluxCoefficient g ξ h hh : M → ℝ)
        (scalarTailFluxCoefficient g ξ h hh).contMDiff (gradG g (scalarCurvatureMap g)) :
          (y : M) → TangentSpace I y) := by
    funext y
    change (ξ y * halfScalarWeight g y) • gradientFun g (scalarMultiplierField g h hh) y = _
    rw [scalarMultiplierField_gradient, smul_smul]
    rfl
  rw [hflux, hgrad] at hp
  change calibrationOperator g f (gluedScalarBaseWeight g ξ h hh) x = _ at hp
  rw [hp]
  unfold scalarBaseDensity scalarBaseCutoffError
  rw [halfScalarWeight_apply]
  simp only [scalarMultiplierField_apply, scalarCurvatureMap_coe, map_smul, smul_apply, smul_eq_mul]
  ring

end RicciFlow.VolumeDichotomy
