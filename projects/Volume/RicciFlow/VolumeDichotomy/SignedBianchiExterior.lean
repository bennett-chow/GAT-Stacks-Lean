/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiContracted
import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceConclusion

/-! # The actual exterior error in the first Bianchi row -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform first-row Bianchi error on the original scalar exterior.
The constants precede all local choices. The error is the actual ambient
divergence of E, estimated by the zero-AVR geometric divergence theorem. -/
theorem original_axial_bianchi_error_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f →
      (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] (fun _ => 1) →
      ∀ w b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ᶠ y in 𝓝 x, ∀ V : TangentSpace 𝓘(ℝ, E) y,
        signedPlaneTensor g ν y ![V,n y] = w y * g.inner y V (n y)) →
      ∀ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x),
      ∀ B : Fin (Module.finrank ℝ E) → SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      (∀ i, B i x = basis i) →
      (∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) →
      |mvfderiv 𝓘(ℝ, E) w x (n x) +
        w x * divergence (metricCov g) (fun y => n y) x -
        (b x / 2) * (∑ i, bianchiLowerPlaneTensor g ν n x
          ![basis i,metricCov g (fun y => n y) x (basis i)]) -
        (∑ i, bianchiCenteredLowerTensor g ν n w b x
          ![basis i,metricCov g (fun y => n y) x (basis i)])| ≤ C * signedBandError (f x) := by
  obtain ⟨F,C,hF,hC,hdiv⟩ :=
    original_signed_plane_divergence_bound_on_scalar_band_of_zero_avr
      hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F,C,hF,hC,?_⟩
  intro x hfx hS ν n hν hu w b he basis B hB ho
  have hrow := signedPlaneTensor_axial_bianchi g ν n w b x basis B hB ho hu he
  have hunit : g.inner x (n x) (n x) = 1 := hu.self_of_nhds
  have heq : mvfderiv 𝓘(ℝ, E) w x (n x) +
      w x * divergence (metricCov g) (fun y => n y) x -
      (b x / 2) * (∑ i, bianchiLowerPlaneTensor g ν n x
        ![basis i,metricCov g (fun y => n y) x (basis i)]) -
      (∑ i, bianchiCenteredLowerTensor g ν n w b x
        ![basis i,metricCov g (fun y => n y) x (basis i)]) =
      covDiv0SField g (signedPlaneTensor g ν) x ![n x] := by
    linarith only [hrow]
  rw [heq]
  exact hdiv x hfx hS ν hν (n x) hunit

end RicciFlow.VolumeDichotomy
