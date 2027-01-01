import RicciFlow.VolumeDichotomy.WeightedProduct

/-! # The actual localized scalar product identity

Source: `VolumeDichotomy02.tex`, equation `eq:scalar-cut`. The divergence
is retained pointwise; passing to a global integral requires separate decay.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Localization of the actual calibration operator, before reorganizing its flux. -/
theorem calibrationOperator_localized_product
    (g : SmoothRiemannianMetric I M) (f ξ u : C^∞⟮I, M; ℝ⟯) (x : M) :
    calibrationOperator g f (ξ*u+(1-ξ)) x =
      ξ x * calibrationOperator g f u x + (1-ξ x)*(1-metricScalarAt g x) -
        (u x-1)*weightedLaplacian g f ξ x -
        2*g.inner x (gradientFun g u x) (gradientFun g ξ x) := by
  have he : (1-ξ : C^∞⟮I, M; ℝ⟯) = ContMDiffMap.const 1 + (-1 : ℝ) • ξ := by
    ext y
    change 1 - ξ y = 1 + (-1) * ξ y
    ring
  rw [he,calibrationOperator,weightedLaplacian_add,weightedLaplacian_mul,
    weightedLaplacian_add,weightedLaplacian_const,weightedLaplacian_const_smul,
    calibrationOperator]
  change (1-metricScalarAt g x)*(ξ x*u x+(1+(-1)*ξ x)) -
    (ξ x*weightedLaplacian g f u x+u x*weightedLaplacian g f ξ x+
      2*g.inner x (gradientFun g ξ x) (gradientFun g u x)+(0+(-1)*_)) = _
  rw [g.symm x (gradientFun g ξ x) (gradientFun g u x)]
  ring

omit [I.Boundaryless] [T2Space M] in
/-- Multiplying the true Gaussian flux by a scalar creates exactly the
cutoff derivative that cancels the multiplier-gradient cross term. -/
theorem gaussianWeightedDivergence_localized_gradient_flux
    (g : SmoothRiemannianMetric I M) (f ξ a b : C^∞⟮I, M; ℝ⟯) (T : ℝ) (x : M) :
    gaussianWeightedDivergence g f T
      (((ξ*a : C^∞⟮I, M; ℝ⟯) : M → ℝ) • fun y => gradientFun g b y) x =
      ξ x * gaussianWeightedDivergence g f T
        ((a : M → ℝ) • fun y => gradientFun g b y) x +
        a x * g.inner x (gradientFun g b x) (gradientFun g ξ x) := by
  have hgb := (gradientFun_contMDiffAt g (b.contMDiff x)).mdifferentiableAt (by simp)
  have hd₁ := divergence_smul_gradientFun_pair (LeviCivita g) g
    (a.contMDiff.mdifferentiableAt (by simp)) hgb
  have hd₂ := divergence_smul_gradientFun_pair (LeviCivita g) g
    ((ξ*a).contMDiff.mdifferentiableAt (by simp)) hgb
  dsimp only [gaussianWeightedDivergence]
  rw [hd₁,hd₂]
  have hg := gradientFun_mul (x := x) g (ξ.contMDiff.mdifferentiableAt (by simp))
    (a.contMDiff.mdifferentiableAt (by simp))
  change gradientFun g ((ξ : M → ℝ) * (a : M → ℝ)) x = _ at hg
  simp only [ContMDiffMap.coe_mul,Pi.mul_apply] at *
  rw [hg]
  have ha₁ : ((a : M → ℝ) • fun y => gradientFun g b y) x =
      a x • gradientFun g b x := rfl
  have ha₂ : (((ξ : M → ℝ) * (a : M → ℝ)) • fun y => gradientFun g b y) x =
      (ξ x*a x) • gradientFun g b x := rfl
  rw [ha₁,ha₂]
  simp only [map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul]
  rw [g.symm x (gradientFun g ξ x) (gradientFun g b x)]
  ring

/-- Pointwise localized scalar-cut identity, including the genuine divergence
whose integral must subsequently be handled by compact support or exhaustion. -/
theorem calibrationOperator_localized_weightedProductDensity
    (g : SmoothRiemannianMetric I M) (f ξ a b : C^∞⟮I, M; ℝ⟯)
    (T : ℝ) (x : M) :
    calibrationOperator g f (ξ*(b*a)+(1-ξ)) x =
      ξ x * weightedProductDensity g f a b T x + (1-ξ x)*(1-metricScalarAt g x) -
        (b x*a x-1)*weightedLaplacian g f ξ x -
        2*b x*g.inner x (gradientFun g a x) (gradientFun g ξ x) -
        2*gaussianWeightedDivergence g f T
          (((ξ*a : C^∞⟮I, M; ℝ⟯) : M → ℝ) • fun y => gradientFun g b y) x := by
  rw [calibrationOperator_localized_product,
    gaussianWeightedDivergence_localized_gradient_flux]
  have hg := gradientFun_mul (x := x) g (b.contMDiff.mdifferentiableAt (by simp))
    (a.contMDiff.mdifferentiableAt (by simp))
  change gradientFun g ((b : M → ℝ) * (a : M → ℝ)) x = _ at hg
  simp only [ContMDiffMap.coe_mul,Pi.mul_apply]
  rw [hg]
  simp only [map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul]
  have h := calibrationOperator_mul_sub_weightedProductDensity_eq_divergence g f a b T x
  linear_combination ξ x * h

end RicciFlow.VolumeDichotomy
