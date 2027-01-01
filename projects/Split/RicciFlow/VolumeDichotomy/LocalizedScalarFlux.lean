import RicciFlow.VolumeDichotomy.LocalizedScalarCut
import RicciFlow.VolumeDichotomy.HighPowerDensity
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace

/-! # Integrating the localized scalar identity with a genuine compact flux

Source: `VolumeDichotomy02.tex`, equation `eq:scalar-cut`. Compact support
of the scalar cutoff kills the native Gaussian divergence. The remaining
uncut density has an explicit weighted integrability assumption.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The actual gradient of the Gaussian weight. -/
theorem gradient_gaussianSmoothWeight (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (T : ℝ) (x : M) :
    gradientFun g (gaussianSmoothWeight f T) x =
      (-gaussianWeight (f : M → ℝ) T x * T⁻¹) • gradientFun g f x := by
  let q : C^∞⟮I, M; ℝ⟯ := T⁻¹ • f
  have he : gaussianSmoothWeight f T =
      (⟨fun y => Real.exp (-(q y)),
        Real.contDiff_exp.contMDiff.comp q.contMDiff.neg⟩ : C^∞⟮I, M; ℝ⟯) := by
    ext y
    change Real.exp (-f y / T) = Real.exp (-(T⁻¹ * f y))
    congr 1
    ring
  have hgradq : gradFun g q x = T⁻¹ • gradFun g f x :=
    Operator.gradFun_const_smul g T⁻¹ (f.contMDiff.mdifferentiableAt (by simp))
  rw [he]
  change gradFun g (fun y => Real.exp (-(q y))) x = _
  rw [gradFun_exp_neg g (q.contMDiff.mdifferentiableAt (by simp)),
    hgradq,smul_smul]
  congr 1
  unfold gaussianWeight
  change -Real.exp (-(T⁻¹ * f x)) * T⁻¹ = -Real.exp (-f x / T) * T⁻¹
  congr 3
  ring

set_option maxHeartbeats 800000 in
-- Smooth dependent-vector-field coercions and the native divergence bridge require extra elaboration.
/-- Native divergence integration proves Gaussian flux cancellation for a
compactly supported smooth vector field. Integrability is included. -/
theorem integral_gaussianWeightedDivergence_eq_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X) :
    Integrable (fun x => gaussianWeightedDivergence g f T X x *
      gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, gaussianWeightedDivergence g f T X x * gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
  let w := gaussianSmoothWeight f T
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := smoothSmul (w : M → ℝ) w.contMDiff X
  have hY : HasCompactSupport Y := hX.smul_left
  have he (x : M) : divergenceG g Y x =
      gaussianWeightedDivergence g f T X x * gaussianWeight (f : M → ℝ) T x := by
    rw [divergence_g_smoothSmul,tangentSectionAction_eq_inner_grad_g]
    change w x * divergenceG g X x +
      g.inner x (X x) (gradientFun g w x) = _
    rw [gradient_gaussianSmoothWeight]
    rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g X
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x))]
    dsimp only [gaussianWeightedDivergence]
    change gaussianWeight (f : M → ℝ) T x * divergence (LeviCivita g) X x +
      g.inner x (X x) ((-gaussianWeight (f : M → ℝ) T x * T⁻¹) • gradientFun g f x) = _
    simp only [map_smul,smul_eq_mul]
    rw [g.symm x (X x) (gradientFun g f x)]
    ring
  have hi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I := I) (M := M) g
    (divergence_g_contMDiff g Y).continuous (hasCompactSupport_divergence_g g hY)
  constructor
  · apply hi.congr
    filter_upwards with x
    exact he x
  · simpa only [he] using integral_divergence_eq_zero_of_hasCompactSupport g Y hY

/-- Integrated scalar-cut identity for a compact smooth cutoff. The true
weighted flux is removed by the divergence theorem, not by an assumed pairing. -/
theorem integral_calibrationOperator_localized_weightedProductDensity
    (g : SmoothRiemannianMetric I M) (f ξ a b : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (hξ : HasCompactSupport (ξ : M → ℝ)) :
    let W := ξ*(b*a)+(1-ξ)
    let D := fun x => ξ x*weightedProductDensity g f a b T x +
      (1-ξ x)*(1-metricScalarAt g x) - (b x*a x-1)*weightedLaplacian g f ξ x -
      2*b x*g.inner x (gradientFun g a x) (gradientFun g ξ x)
    Integrable (fun x => D x*gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) →
      Integrable (fun x => calibrationOperator g f W x*gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, calibrationOperator g f W x*gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, D x*gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  intro W D hD
  let X := smoothSmul ((ξ*a : C^∞⟮I, M; ℝ⟯) : M → ℝ) (ξ*a).contMDiff (gradG g b)
  have hX : HasCompactSupport X := (hξ.mul_right).smul_right
  obtain ⟨hi,hz⟩ := integral_gaussianWeightedDivergence_eq_zero g f T X hX
  have he (x : M) : calibrationOperator g f W x*gaussianWeight (f : M → ℝ) T x =
      D x*gaussianWeight (f : M → ℝ) T x -
        2*(gaussianWeightedDivergence g f T X x*gaussianWeight (f : M → ℝ) T x) := by
    have h := calibrationOperator_localized_weightedProductDensity g f ξ a b T x
    change calibrationOperator g f W x = D x-2*gaussianWeightedDivergence g f T X x at h
    rw [h]
    ring
  constructor
  · apply (hD.sub (hi.const_mul 2)).congr
    filter_upwards with x
    exact (he x).symm
  · simp_rw [he]
    rw [integral_sub hD (hi.const_mul 2),integral_const_mul,hz,mul_zero,sub_zero]

/-- A compact smooth weight has an integrable genuine calibration density. -/
theorem integrable_calibrationOperator_gaussian_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (hu : HasCompactSupport (u : M → ℝ)) :
    Integrable (fun x => calibrationOperator g f u x*gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hgu := hasCompactSupport_grad_g g u hu
  have hinner := hasCompactSupport_tangentSectionAction hgu (f : M → ℝ)
  have hpair : HasCompactSupport
      (fun x => g.inner x (gradFun g f x) (gradFun g u x)) := by
    convert hinner using 1
    ext x
    rw [tangentSectionAction_eq_inner_grad_g]
    exact g.symm x _ _
  have hcs : HasCompactSupport (calibrationOperator g f u) := by
    exact (hu.mul_left).sub ((hasCompactSupport_divergence_g g hgu).sub hpair)
  have hc : ContMDiff I 𝓘(ℝ) ∞ (calibrationOperator g f u) :=
    ((contMDiff_const.sub (metricScalar_smooth g)).mul u.contMDiff).sub
      (weightedLaplacian_contMDiff g f u)
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I := I) (M := M) g
    (hc.continuous.mul (gaussianSmoothWeight f T).contMDiff.continuous) hcs.mul_right

/-- Equation `eq:signed-switch` for a compact smooth curvature weight. The
actual flux `h'(S) W ∇S` is compact; both densities are proved integrable. -/
theorem integral_calibrationOperator_scalar_multiplier
    (g : SmoothRiemannianMetric I M) (f W : C^∞⟮I, M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (T : ℝ)
    (hW : HasCompactSupport (W : M → ℝ)) :
    let b : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun x => h (metricScalarAt g x),hh.contMDiff.comp (metricScalar_smooth g)⟩
    let D := fun x => h (metricScalarAt g x)*calibrationOperator g f W x + W x*
      (deriv h (metricScalarAt g x)*scalarWeightH g f T x +
        deriv (deriv h) (metricScalarAt g x)*normGradSqFun g (metricScalarAt g) x)
    Integrable (fun x => calibrationOperator g f (b*W) x*gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    Integrable (fun x => D x*gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, calibrationOperator g f (b*W) x*gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, D x*gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  intro b D
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let d : C^∞⟮I, M; ℝ⟯ := ⟨fun x => deriv h (S x),
    (contDiff_infty_iff_deriv.mp hh).2.contMDiff.comp S.contMDiff⟩
  let X := smoothSmul ((W*d : C^∞⟮I, M; ℝ⟯) : M → ℝ) (W*d).contMDiff (gradG g S)
  have hX : HasCompactSupport X := hW.mul_right.smul_right
  obtain ⟨hi,hz⟩ := integral_gaussianWeightedDivergence_eq_zero g f T X hX
  have hQ := integrable_calibrationOperator_gaussian_of_hasCompactSupport g f (b*W) T
    hW.mul_left
  have he (x : M) : D x*gaussianWeight (f : M → ℝ) T x =
      calibrationOperator g f (b*W) x*gaussianWeight (f : M → ℝ) T x +
        2*(gaussianWeightedDivergence g f T X x*gaussianWeight (f : M → ℝ) T x) := by
    have hp := calibrationOperator_smooth_comp_product_eq_divergence g f W S h hh T x
    change calibrationOperator g f (b*W) x-D x = -2*gaussianWeightedDivergence g f T X x at hp
    linear_combination -gaussianWeight (f : M → ℝ) T x * hp
  have hD : Integrable (fun x => D x*gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply (hQ.add (hi.const_mul 2)).congr
    filter_upwards with x
    exact (he x).symm
  refine ⟨hQ,hD,?_⟩
  simp_rw [he]
  rw [integral_add hQ (hi.const_mul 2),integral_const_mul,hz,mul_zero,add_zero]

end RicciFlow.VolumeDichotomy
