/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasRegion

/-! # Original-shrinker constants for compact signed-ray on a spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact signed-ray on the actual intrinsic exterior region. Every local
field, principal frame, gluing law, scalar representative and open support
neighborhood is constructed. The genuine strict top gap is the only spectral
support condition, with lower ties permitted. -/
theorem original_compact_signed_ray_on_intrinsic_exterior
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C R : ℝ, 11 ≤ F ∧ 0 < C ∧ 0 < R ∧
      ∀ (ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), HasCompactSupport (ψ : M → ℝ) →
      tsupport (ψ : M → ℝ) ⊆ intrinsicExteriorSimpleTopRegion g f F →
      ∃ (b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
        (X : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (r : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
        ((b : M → ℝ) =ᶠ[𝓝ˢ (tsupport (ψ : M → ℝ))] fun x =>
          signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1 +
            signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2) ∧
        (∀ x ∈ tsupport (ψ : M → ℝ), ExteriorAxialPrincipalDataAt g f X r x) ∧
        ∀ T : ℝ, 0 < T →
        |∫ x, axialGlobalRayDensity g f X r b ψ T x
          ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)| ≤
          ∫ x, |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
            gaussianWeight (f : M → ℝ) T x
              ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  obtain ⟨F, C, R, hF, hC, hR, hmain⟩ := original_compact_signed_ray_from_intrinsic_simple_top
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F, C, R, hF, hC, hR, ?_⟩
  intro ψ hψ hsupp
  exact hmain ψ (intrinsicExteriorSimpleTopRegion g f F)
    (intrinsicExteriorSimpleTopRegion_isOpen hn hdim hF) hψ hsupp
    (fun _ hx => ⟨hx.1.le, hx.2.1.le⟩) (fun _ hx => hx.2.2)

end RicciFlow.VolumeDichotomy
