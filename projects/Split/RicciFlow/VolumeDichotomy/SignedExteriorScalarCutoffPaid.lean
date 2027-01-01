/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorScalarCutoffSupport
import RicciFlow.VolumeDichotomy.SignedScalarCollarExterior

/-! # Pointwise scalar-gradient cancellation before Gaussian integration -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The actual scalar density pays both scalar-gradient terms before
integration. The ramp slope is only a number at x, with no extension premise.
The remaining cost contains derivatives of the potential cutoffs only. -/
theorem exteriorScalarCutoff_scalar_cost_paid
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (P A α ρ δ ε T F : ℝ)
    (l : ℕ) (x : M) {H C θ QU mass mixed remainder error : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθone : θ ≤ 1)
    (hhpos : 0 ≤ h (metricScalarAt g x))
    (hvalue : |h (metricScalarAt g x) * exteriorScalarCutoffProfile
      (metricScalarAt g x)| ≤ H)
    (hinner : scalarCollarExteriorDensity g f h J P A α ρ δ ε T x +
      θ * C * (h (metricScalarAt g x) * |deriv exteriorScalarCutoffProfile
        (metricScalarAt g x)| + exteriorScalarCutoffProfile (metricScalarAt g x) *
          |deriv h (metricScalarAt g x)|) *
            Real.sqrt (normGradSqFun g (metricScalarAt g) x) ≤
      h (metricScalarAt g x) * exteriorScalarCutoffProfile (metricScalarAt g x) * QU)
    (houter : exteriorScalarCutoffTest g f h hh F l x * QU *
        gaussianWeight (f : M → ℝ) T x - mass * mixed + remainder ≤
      θ * C * Real.sqrt (normGradSqFun g (exteriorScalarCutoffTest g f h hh F l) x) *
        gaussianWeight (f : M → ℝ) T x + error) :
    scalarTailExteriorCutoff f l x * signedPotentialCutoff f F x *
        scalarCollarExteriorDensity g f h J P A α ρ δ ε T x *
          gaussianWeight (f : M → ℝ) T x - mass * mixed + remainder ≤
      C * H * (Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x) +
        Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x)) *
          gaussianWeight (f : M → ℝ) T x + error := by
  let ψ := scalarTailExteriorCutoff f l x * signedPotentialCutoff f F x
  let G := gaussianWeight (f : M → ℝ) T x
  have hψ : 0 ≤ ψ := mul_nonneg gaussianExhaustionCutoff.nonneg
    (Real.smoothTransition.nonneg _)
  have hχ : 0 ≤ exteriorScalarCutoffProfile (metricScalarAt g x) :=
    Real.smoothTransition.nonneg _
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinner hψ) hG
  have hg := mul_le_mul_of_nonneg_right
    (exteriorScalarCutoffTest_slope_gradient_bound g f h hh F l x
      hH hC hθ hθone hvalue) hG
  have hval : exteriorScalarCutoffTest g f h hh F l x =
      ψ * (h (metricScalarAt g x) * exteriorScalarCutoffProfile (metricScalarAt g x)) := by rfl
  rw [hval] at houter
  have hψ' : 0 ≤ scalarTailExteriorCutoff f l x * signedPotentialCutoff f F x := hψ
  simp only [exteriorScalarCutoffScalarDensity,abs_of_nonneg hψ',
    abs_of_nonneg hhpos,abs_of_nonneg hχ] at hg
  dsimp only [ψ,G] at hi hg houter
  nlinarith only [hi,hg,houter]

end RicciFlow.VolumeDichotomy
