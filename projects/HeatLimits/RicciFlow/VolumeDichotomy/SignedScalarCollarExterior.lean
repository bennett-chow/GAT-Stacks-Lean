/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCollarPotential
import RicciFlow.VolumeDichotomy.SignedActualScalarDensity
import RicciFlow.VolumeDichotomy.SignedScalarCoreCost

/-! # Pairing the genuine exterior scalar cost with the inner potential switch -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The manuscript exterior scalar cost, with the actual intrinsic joined
operator and its two genuine scalar - switch derivative terms. -/
def scalarCollarExteriorDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h J : ℝ → ℝ) (P A α ρ δ ε T : ℝ) (x : M) : ℝ :=
  let S := metricScalarAt g
  let χ := fun s : ℝ => Real.smoothTransition (4 - s)
  let a := halfScalarWeight g
  let U := fun y => (1 - ρ) * a y + signedJoinedExcess
    (signedPrincipalSpectrum g y (potentialUnitNormal g f y)) (a y) P A α ρ δ ε J
  let D := U x - (1 - ρ) * a x
  let QU := (1 - S x) * U x - signedScalarDriftAt g f U x
  let Z := normGradSqFun g S x
  let B := scalarWeightH g f T x
  h (S x) * χ (S x) * QU + h (S x) * (1 - χ (S x)) * (1 - ρ) * calibrationOperator g f a x +
    ((1 - ρ) * a x + χ (S x) * D) * (deriv h (S x) * B + deriv (deriv h) (S x) * Z) +
    D * (h (S x) * deriv χ (S x) * B+
      (h (S x) * deriv (deriv χ) (S x) + 2 * deriv h (S x) * deriv χ (S x)) * Z)

/-- The potential switch is placed one unit after the primitive cutoff.
Thus the actual exterior density identity applies wherever it is active. -/
theorem scalarCollarExteriorDensity_cutoff_identity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (P A α ρ δ F ε T : ℝ)
    (W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hW : (W : M → ℝ) = signedBufferedPrimitive g f J P A α ρ δ F ε)
    (x : M) (hS : metricScalarAt g x ≤ 4) :
    let η := signedPotentialCutoff f (F + 1)
    let H := fun s : ℝ => h s * Real.smoothTransition (4 - s)
    η x * scalarCollarExteriorDensity g f h J P A α ρ δ ε T x =
      η x * (scalarCollarSwitchDensity g f W H T x + (1 - ρ) * scalarWeightDensity g f h T x) := by
  intro η H
  by_cases he : η x = 0
  · rw [he,zero_mul,zero_mul]
  · have hf : F + 1 < f x := by
      by_contra hn
      apply he
      change Real.smoothTransition (f x - (F + 1)) = 0
      exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hn))
    have hi := signed_actual_exterior_scalar_cost_identity g f h J hh
      P A α ρ δ F ε T W hW x hf hS
    change scalarCollarSwitchDensity g f W H T x + (1 - ρ) * scalarWeightDensity g f h T x =
      scalarCollarExteriorDensity g f h J P A α ρ δ ε T x at hi
    exact congrArg (η x*·) hi.symm

section Integral
variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact compact pairing of the genuine exterior scalar cost. No regularity
of an independently selected eigenbasis or intrinsic joined eigenvalue formula
is needed: the actual buffered primitive supplies the smooth representative. -/
theorem integral_scalarCollarExteriorDensity_cutoff
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (P A α ρ δ F ε T : ℝ)
    (W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hW : (W : M → ℝ) = signedBufferedPrimitive g f J P A α ρ δ F ε)
    (ψ : M → ℝ) :
    let η := signedPotentialCutoff f (F + 1)
    let H := fun s : ℝ => h s * Real.smoothTransition (4 - s)
    let band := {x | metricScalarAt g x ≤ 4}
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    (∫ x in band, η x * scalarCollarExteriorDensity g f h J P A α ρ δ ε T x * ψ x ∂μ) =
      ∫ x in band, η x * (scalarCollarSwitchDensity g f W H T x+
        (1 - ρ) * scalarWeightDensity g f h T x) * ψ x ∂μ := by
  intro η H band μ
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isClosed_le (metricScalar_smooth g).continuous
    continuous_const).measurableSet] with x hx
  rw [scalarCollarExteriorDensity_cutoff_identity g f h J hh P A α ρ δ F ε T W hW x hx]

end Integral
end RicciFlow.VolumeDichotomy
