/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationEnvelope
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationDefect
import RicciFlow.VolumeDichotomy.SignedAxialEnergyBounds
import RicciFlow.VolumeDichotomy.SignedPhysicalResidualEnvelope

/-! # Numerical domination applied to the actual signed-ray operands -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The actual physical residual has precisely the manuscript's energy/defect
cost and derivative-multiplier cost. All estimates supplied here are actual
geometric magnitudes; Bianchi and dω have already produced the residual. -/
theorem axial_mixed_physical_residual_energy_bound (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : SmoothRiemannianMetric I M)
      (hdim : Module.finrank ℝ E = 4)
      (ν n : SmoothTangentField (I := I) (M := M)) (w b om ζ m : C^∞⟮I, M; ℝ⟯)
      (k e c : ℝ) (x : M),
      let frame := signedDifferentiationFrame g hdim x
      let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (frame i x))
        (metricCov g (fun y => n y) x (frame i x)))
      let D := axialMixedDefectGradient g w b x
      let Y := Real.sqrt (g.inner x D D)
      let G := Real.sqrt (normGradSqFun g w x)
      let Z := bianchiHorizontalTestField g ν n w ζ x
      let q := projectedEvolutionFieldDerivative g n n x
      let S := LinearMap.trace ℝ (TangentSpace I x)
        ((metricCov g (fun y => n y) x).toLinearMap *
          (metricCov g (fun y => n y) x).toLinearMap) - (axialDivergence g n x)^2
      g.inner x (ν x) (ν x) = 1 → g.inner x (n x) (n x) = 1 →
      g.inner x (ν x) (n x) = 0 → 0 ≤ k → 0 ≤ c → e ∈ Icc 0 1 →
      |b x| ≤ 1 → X ≤ C → Y ≤ C → G ≤ C →
      |mvfderiv I w x (n x)| ≤ C*(X+e) →
      Real.sqrt (normGradSqFun g b x) ≤ Y+C*|b x| →
      |mvfderiv I b x (n x)| ≤ Y+C*|b x| *|mvfderiv I w x (n x)| →
      |mvfderiv I w x (ν x)| ≤ C*e → |mvfderiv I b x (ν x)| ≤ C*e →
      |g.inner x (ν x) q| ≤ C*e →
      |covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
        (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z| ≤ C*e*G →
      |k/w x| ≤ C*k → 1/C ≤ w x-b x/2 → |w x| ≤ C → |om x| ≤ 4*C ^ 2+C →
      |om x*S + axialMixedRayResidual g ν n w b ζ k x +
        covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Z]| ≤
        A*(X^2+(1+k)*X*Y+|b x| *X+|b x| *Y+(b x)^2+c)+A*e ∧
      |om x*g.inner x (gradFun g m x) (axialYanoFlux g n x)| ≤
        A*Real.sqrt (normGradSqFun g m x)*(X+c*G) := by
  obtain ⟨A, hA, hnum⟩ := signed_physical_residual_envelope C hC
  refine ⟨A, hA, ?_⟩
  intro g hdim ν n w b om ζ m k e c x frame X D Y G Z q S hν hn hνn hk hc he
    hb hX hY hG hnw hdb hnb hvw hvb hvq herr hkw hden hw hom
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hγ : 0 < 1/C := one_div_pos.mpr hCpos
  have henergy := signed_axial_flux_energy_bounds g hdim n x hn
  change |axialDivergence g n x| ≤ 4*X ∧ Real.sqrt (g.inner x q q) ≤ 4*X ∧
    |S| ≤ 32*X^2 ∧ Real.sqrt (g.inner x (axialYanoFlux g n x) (axialYanoFlux g n x)) ≤
      8*X at henergy
  have henv := axial_mixed_physical_residual_abs_le g ν n w b ζ k x hν hn hνn (1/C) hγ hden
  dsimp only at henv
  have hs := hnum k (|b x|) e X Y G (|mvfderiv I w x (n x)|)
    (Real.sqrt (normGradSqFun g b x)) (|mvfderiv I b x (n x)|)
    (|mvfderiv I w x (ν x)|) (|mvfderiv I b x (ν x)|) (|g.inner x (ν x) q|)
    (|covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
      (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z|)
    (Real.sqrt (g.inner x q q)) (|axialDivergence g n x|) (|om x|) c
    (Real.sqrt (normGradSqFun g m x)) hk ⟨abs_nonneg _, hb⟩ he
    ⟨Real.sqrt_nonneg _, hX⟩ ⟨Real.sqrt_nonneg _, hY⟩ ⟨Real.sqrt_nonneg _, hG⟩
    ⟨abs_nonneg _, hnw⟩ ⟨Real.sqrt_nonneg _, hdb⟩ ⟨abs_nonneg _, hnb⟩
    ⟨abs_nonneg _, hvw⟩ ⟨abs_nonneg _, hvb⟩ ⟨abs_nonneg _, hvq⟩ herr henergy.2.1
    ⟨abs_nonneg _, henergy.1⟩ hom hc (Real.sqrt_nonneg _)
  have hsum : 0 ≤ Real.sqrt (g.inner x q q)+|axialDivergence g n x| := by positivity
  have hcost := mul_le_mul_of_nonneg_right hkw
    (mul_nonneg (Real.sqrt_nonneg (g.inner x D D)) hsum)
  have hcoef : 2/(1/C) = 2*C := by field_simp
  rw [hcoef] at henv
  have hwRad : 8*|w x| *|mvfderiv I w x (ν x)| *|g.inner x (ν x) q| ≤
      8*C*|mvfderiv I w x (ν x)| *|g.inner x (ν x) q| := by
    gcongr
  have hwAx : 8*|w x| *|mvfderiv I w x (n x)| *|axialDivergence g n x| ≤
      8*C*|mvfderiv I w x (n x)| *|axialDivergence g n x| := by
    gcongr
  have htrace : |om x*S| ≤ 32*|om x| *X^2 := by
    rw [abs_mul]
    have ht := mul_le_mul_of_nonneg_left henergy.2.2.1 (abs_nonneg (om x))
    nlinarith only [ht]
  constructor
  · have htri : |om x*S + axialMixedRayResidual g ν n w b ζ k x +
        covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Z]| ≤
        |om x*S|+|axialMixedRayResidual g ν n w b ζ k x +
          covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Z]| := by
      rw [add_assoc]
      exact abs_add_le _ _
    have hb2 : |b x|^2 = (b x)^2 := sq_abs _
    rw [hb2] at hs
    dsimp only [D, Y, G, X, S, Z, q, frame] at *
    nlinarith only [htri, htrace, henv, hcost, hwRad, hwAx, hs.1]
  · have hi := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
      (gradFun g m x) (axialYanoFlux g n x)
    have hflux := mul_le_mul_of_nonneg_left henergy.2.2.2
      (Real.sqrt_nonneg (normGradSqFun g m x))
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_left (hi.trans hflux) (abs_nonneg (om x))
    have heq : |om x| *(Real.sqrt (normGradSqFun g m x)*(8*X)) =
        8*|om x| *X*Real.sqrt (normGradSqFun g m x) := by ring
    calc
      _ ≤ |om x| *(Real.sqrt (normGradSqFun g m x)*(8*X)) := hmul
      _ = _ := heq
      _ ≤ _ := hs.2

end RicciFlow.VolumeDichotomy
