/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCollarContinuity
import RicciFlow.VolumeDichotomy.SignedScalarCollarExterior
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal

import RicciFlow.VolumeDichotomy.ScalarTailMoments

/-! # Original-shrinker constants for compact signed-ray on a spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The band-restricted exterior scalar density tested by a compact function
is genuinely integrable. On the band, including its boundary, the buffered
smooth representative identifies the density after multiplication by the inner
cutoff. No measurability of a chosen principal field is required. -/
theorem signed_exterior_scalar_test_integrable
    (hn : normalizedGradientRicciSoliton g f)
    (h J : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (P A α ρ δ F ε T : ℝ)
    (W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hW : (W : M → ℝ) = signedBufferedPrimitive g f J P A α ρ δ F ε)
    {ψ : M → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let band := {x | metricScalarAt g x ≤ 4}
    let η := signedPotentialCutoff f (F+1)
    Integrable (band.indicator (fun x => η x*scalarCollarExteriorDensity g f
      h J P A α ρ δ ε T x*ψ x)) (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  intro band η
  let H := fun s : ℝ => h s * Real.smoothTransition (4-s)
  have hH : ContDiff ℝ ∞ H := hh.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  let V := fun x => η x * (scalarCollarSwitchDensity g f W H T x +
    (1-ρ)*scalarWeightDensity g f h T x) * ψ x
  have hcv : Continuous V := (η.contMDiff.continuous.mul
    ((continuous_scalarCollarSwitchDensity g f W H hH T).add
      (continuous_const.mul (continuous_scalarWeightDensity hn hh T)))).mul hψ
  have hband : MeasurableSet band := (isClosed_le (metricScalar_smooth g).continuous
    continuous_const).measurableSet
  have hv := (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hcv
    (show HasCompactSupport V from hψc.mul_left)).indicator hband
  apply hv.congr
  filter_upwards [] with x
  by_cases hx : x ∈ band
  · simp only [indicator_of_mem hx,V]
    rw [scalarCollarExteriorDensity_cutoff_identity g f h J hh P A α ρ δ F ε T W hW x hx]
  · simp only [indicator_of_notMem hx]

end RicciFlow.VolumeDichotomy
