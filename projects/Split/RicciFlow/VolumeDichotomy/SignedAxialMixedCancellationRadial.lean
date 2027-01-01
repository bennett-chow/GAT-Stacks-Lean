/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRotationRadial
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationOriginalError

/-! # The physical radial component of the axial acceleration is small -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Differentiated actual horizontality bounds the radial acceleration by
the first derivative of the actual normal, rather than by the whole ∇n. -/
theorem axial_mixed_radial_acceleration_abs_le (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hu : g.inner x (n x) (n x) = 1)
    (hh : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0) :
    |g.inner x (ν x) (projectedEvolutionFieldDerivative g n n x)| ≤
      Real.sqrt (g.inner x (metricCov g (fun y => ν y) x (n x))
        (metricCov g (fun y => ν y) x (n x))) := by
  have hc := horizontal_connection_normal_component g ν n x (n x) hh
  change g.inner x (projectedEvolutionFieldDerivative g n n x) (ν x) =
    -g.inner x (n x) (metricCov g (fun y => ν y) x (n x)) at hc
  rw [g.symm, hc, abs_neg]
  have h := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    g x (n x) (metricCov g (fun y => ν y) x (n x))
  simpa only [hu, Real.sqrt_one, one_mul] using h

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy
open MeasureTheory ProbabilityTheory DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original zero-AVR radial estimates give the genuine acceleration normal
component O(e_f), uniformly over actual local unit horizontal top fields. -/
theorem original_axial_mixed_radial_acceleration_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      ((fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f) →
      g.inner x (n x) (n x) = 1 →
      ((fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0) →
      |g.inner x (ν x) (projectedEvolutionFieldDerivative g n n x)| ≤ C*signedBandError (f x) := by
  obtain ⟨F, C, hF, hC, hbound⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F, C, hF, hC, ?_⟩
  intro x hx hS ν n hν hu hh
  have hp : 0 < normGradSqFun g f x := by
    have hs := hn.2.2 x
    have hf := hF.trans hx
    linarith
  have he := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ν.mdifferentiableAt
    ((potentialUnitNormal_contMDiffAt g f.contMDiff x hp).mdifferentiableAt (by simp))
    (by simp) hν
  have hb := hbound x hx hS (n x) hu
  have hd : metricCov g (fun y => ν y) x (n x) =
      (LeviCivita g).toFun (potentialUnitNormal g f) x (n x) := congrArg (fun L => L (n x)) he
  exact (axial_mixed_radial_acceleration_abs_le g ν n x hu hh).trans (by rw [hd]; exact hb)

end RicciFlow.VolumeDichotomy
