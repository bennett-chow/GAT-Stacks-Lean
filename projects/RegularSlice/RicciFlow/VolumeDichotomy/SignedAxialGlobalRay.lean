/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalLocality
import RicciFlow.VolumeDichotomy.SignedAxialRayDensity

/-! # A Gaussian signed-ray density without a global eigenvector -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- With X the invariant axial flux and r the invariant axial Ricci value,
div X−r is locally tr(B₀²)−H². -/
def axialGlobalRayDensity (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) (r b ψ : M → ℝ) (T : ℝ) (x : M) : ℝ :=
  (ψ x * (b x + divergence (metricCov g) (fun y => X y) x - r x) +
    g.inner x (gradFun g ψ x) (X x)) * gaussianWeight (f : M → ℝ) T x

/-- The global error has exactly the normal Ricci discrepancy and the
Gaussian flux drift, independently of any local orientation. -/
def axialGlobalRayError (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) (r b ψ : M → ℝ) (T : ℝ) (x : M) : ℝ :=
  ψ x * (b x - r x + T⁻¹ * g.inner x (gradFun g f x) (X x)) *
    gaussianWeight (f : M → ℝ) T x

omit [SigmaCompactSpace M] in
/-- Local representations of X,r recover precisely the previously proved
actual signed-ray density. No derivative identity is imposed as an input. -/
theorem axialGlobalRayDensity_eq_local [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (X n : SmoothTangentField (I := I) (M := M)) (r b ψ : M → ℝ) (T : ℝ) (x : M)
    (hX : (fun y => X y) =ᶠ[𝓝 x] fun y => axialYanoFlux g n y)
    (hr : r x = ricciTensor g x (n x) (n x)) :
    axialGlobalRayDensity g f X r b ψ T x = axialRayDensity g f n b ψ T x := by
  have hc := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    X.mdifferentiableAt (axialYanoFlux g n).mdifferentiableAt (by simp) hX
  have hd : divergence (metricCov g) (fun y => X y) x =
      divergence (metricCov g) (fun y => axialYanoFlux g n y) x :=
    congrArg (fun L => LinearMap.trace ℝ (TangentSpace I x) L.toLinearMap) hc
  have hy := axialYanoFlux_gaussianWeightedDivergence g f n 0 x
  simp only [gaussianWeightedDivergence, inv_zero, zero_mul, sub_zero] at hy
  change divergence (metricCov g) (fun y => axialYanoFlux g n y) x = _ at hy
  unfold axialGlobalRayDensity axialRayDensity
  have hXx : X x = axialYanoFlux g n x := hX.self_of_nhds
  rw [hd, hy, hr, hXx]
  ring

/-- Compact Gaussian testing of the global invariant flux. The geometric
identification with local signed-ray is supplied by the preceding theorem. -/
theorem integral_axialGlobalRayDensity_eq_error
    (g : SmoothRiemannianMetric I M) (f ψ : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) (r b : M → ℝ) (T : ℝ)
    (hψ : HasCompactSupport (ψ : M → ℝ))
    (he : Integrable (axialGlobalRayError g f X r b ψ T)
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Integrable (axialGlobalRayDensity g f X r b ψ T)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, axialGlobalRayDensity g f X r b ψ T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
    ∫ x, axialGlobalRayError g f X r b ψ T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let Y := smoothSmul (ψ : M → ℝ) ψ.contMDiff X
  obtain ⟨hi,hz⟩ := integral_gaussianWeightedDivergence_eq_zero g f T Y hψ.smul_right
  have hp x := divergence_smul (metricCov g) inferInstance (x := x)
    (ψ.contMDiff.mdifferentiableAt (by simp)) X.mdifferentiableAt
  have hgrad x : g.inner x (gradFun g ψ x) (X x) = mvfderiv I ψ x (X x) := by
    have heq : gradFun g ψ x = gradientFun g ψ x := by
      unfold gradFun gradientFun mvfderiv; rfl
    rw [heq, inner_gradientFun]
  have hpoint x : axialGlobalRayDensity g f X r b ψ T x =
      gaussianWeightedDivergence g f T Y x * gaussianWeight (f : M → ℝ) T x +
        axialGlobalRayError g f X r b ψ T x := by
    unfold axialGlobalRayDensity axialGlobalRayError gaussianWeightedDivergence
    change _ = (divergence (metricCov g) ((ψ : M → ℝ) • (fun y => X y)) x -
      T⁻¹ * g.inner x (gradientFun g f x) (ψ x • X x)) * _ + _
    rw [hp, hgrad]
    have hgf : gradientFun g (f : M → ℝ) x = gradFun g f x := by
      unfold gradientFun gradFun mvfderiv; rfl
    rw [hgf]
    simp only [map_smul, smul_eq_mul]
    ring
  have hfun : axialGlobalRayDensity g f X r b ψ T =
      (fun x => gaussianWeightedDivergence g f T Y x * gaussianWeight (f : M → ℝ) T x +
        axialGlobalRayError g f X r b ψ T x) := funext hpoint
  rw [hfun]
  exact ⟨hi.add he, by rw [integral_add hi he, hz, zero_add]⟩

end RicciFlow.VolumeDichotomy
