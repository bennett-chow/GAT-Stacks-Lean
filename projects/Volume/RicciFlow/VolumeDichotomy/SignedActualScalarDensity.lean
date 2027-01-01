/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBufferedPrimitive
import RicciFlow.VolumeDichotomy.SignedScalarSwitch
import RicciFlow.VolumeDichotomy.SignedEigenTraceWeight
import RicciFlow.VolumeDichotomy.HighPowerDensity

/-! # The two scalar-switch densities on the actual exterior -/
noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The cutoff-paired density of the smooth primitive together with the low-scalar
base density equals the manuscript scalar cost and the intrinsic joined operator.
This equality includes the upper switching level S=4. -/
theorem signed_actual_exterior_scalar_cost_identity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (P A α ρ δ F ε T : ℝ)
    (W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hW : (W : M → ℝ) = signedBufferedPrimitive g f J P A α ρ δ F ε)
    (x : M) (hF : F + 1 < f x) (hS : metricScalarAt g x ≤ 4) :
    let S := metricScalarAt g
    let χ := fun s : ℝ => Real.smoothTransition (4-s)
    let H := fun s => h s*χ s
    let a := halfScalarWeight g
    let U := fun y => (1-ρ)*a y + signedJoinedExcess
      (signedPrincipalSpectrum g y (potentialUnitNormal g f y)) (a y) P A α ρ δ ε J
    let D := U x-(1-ρ)*a x
    let QU := (1-S x)*U x-signedScalarDriftAt g f U x
    let Z := normGradSqFun g S x
    let B := scalarWeightH g f T x
    H (S x)*calibrationOperator g f W x +
      W x*(deriv H (S x)*B+deriv (deriv H) (S x)*Z) + (1-ρ)*scalarWeightDensity g f h T x =
      h (S x)*χ (S x)*QU + h (S x)*(1-χ (S x))*(1-ρ)*calibrationOperator g f a x +
      ((1-ρ)*a x+χ (S x)*D)*(deriv h (S x)*B+deriv (deriv h) (S x)*Z) +
      D*(h (S x)*deriv χ (S x)*B+
        (h (S x)*deriv (deriv χ) (S x)+2*deriv h (S x)*deriv χ (S x))*Z) := by
  intro S χ H a U D QU Z B
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h1 (s : ℝ) : deriv H s = deriv h s*χ s+h s*deriv χ s :=
    deriv_mul (hh.differentiable (by simp) s) (hχ.differentiable (by simp) s)
  have h2 (s : ℝ) : deriv (deriv H) s =
      deriv (deriv h) s*χ s+2*deriv h s*deriv χ s+h s*deriv (deriv χ) s := by
    rw [funext h1]
    have hd := ((contDiff_infty_iff_deriv.mp hh).2.differentiable (by simp) s).hasDerivAt
    have hc := ((contDiff_infty_iff_deriv.mp hχ).2.differentiable (by simp) s).hasDerivAt
    have hh' := (hh.differentiable (by simp) s).hasDerivAt
    have hχ' := (hχ.differentiable (by simp) s).hasDerivAt
    exact ((hd.mul hχ').add (hh'.mul hc)).deriv.trans (by ring)
  let U' := (1-ρ) • a + W
  have he : (U' : M → ℝ) =ᶠ[𝓝 x] U := by
    have hs : S x < (17:ℝ)/4 := by linarith only [hS]
    filter_upwards [(metricScalar_smooth g).continuous.continuousAt.eventually (gt_mem_nhds hs),
      f.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hF)] with y hys hyf
    have h3 := Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2*((19:ℝ)/4-S y) by linarith only [hys])
    have h4 := Real.smoothTransition.one_of_one_le (show 1 ≤ f y-F by linarith only [hyf])
    change (1-ρ)*a y+W y = _
    rw [congrFun hW y]
    simp only [U,signedBufferedPrimitive,h4,halfScalarWeight_apply,a]
    change _ + Real.smoothTransition (2*((19:ℝ)/4-S y))*1*_ = _
    rw [h3,one_mul,one_mul]
  have hQ : calibrationOperator g f U' x = QU := calibrationOperator_eq_of_smooth_germ g f U'
    (U'.contMDiff.contMDiffAt.congr_of_eventuallyEq he.symm) he
  have hprod : calibrationOperator g f U' x =
      (1-ρ)*calibrationOperator g f a x+calibrationOperator g f W x := by
    simp only [U',calibrationOperator,weightedLaplacian_add,weightedLaplacian_const_smul,
      ContMDiffMap.coe_add,ContMDiffMap.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hWv : W x = D := by
    have ht := he.self_of_nhds
    change (1-ρ)*a x+W x = U x at ht
    dsimp only [D]
    linarith only [ht]
  have hQv : calibrationOperator g f W x = QU-(1-ρ)*calibrationOperator g f a x := by
    linarith only [hQ,hprod]
  rw [h1,h2,hWv,hQv]
  change (h (S x)*χ (S x))*(QU-(1-ρ)*calibrationOperator g f a x) +
    D*(_*B+_*Z)+(1-ρ)*(h (S x)*calibrationOperator g f a x+
      (S x/2)*(deriv h (S x)*B+deriv (deriv h) (S x)*Z)) = _
  rw [show S x/2 = a x from (halfScalarWeight_apply g x).symm]
  ring

end RicciFlow.VolumeDichotomy
