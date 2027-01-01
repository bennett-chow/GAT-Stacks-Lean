/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBlowdownSphericalEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SequentialWindowIsolation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedMeasuredTangent

/-! # Reduction of the smooth spherical end to sequential isolation of measured round tangents -/
noncomputable section
open Set Filter Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Topology Manifold ContDiff
namespace BryantBlueprint
open SphericalEnd
universe u
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)

/-- The given tangent has only a slice-metric marking. Its measured representative
is recovered at the same pole. Sequential isolation there supplies spherical-end
charts and all the estimates after the original Hamilton normalization. -/
def SmoothSphericalEndInput.of_sequential_isolation
    (hr : SmoothCylindricalModel g f → ∀ (S : ClosedFlowSource.{u})
      (P : MetricFlowPair.{u} (Iio (0 : ℝ))), IsFiniteTimeBlowupPair S.flow P →
      ∀ (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom)),
      IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
        (fun _ u x => laplacian (LeviCivita g) g u x +
          g.inner x (gradFun g f x) (gradientFun g u x)) →
      ∀ (s : P.times) (q : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
        P.IsTangentFlowAtInfinity s q Q → IsRoundShrinkingCylinder Q →
          IsSequentiallyIsolatedTangent P.flow s q Q) :
    SmoothSphericalEndInput g f := by
  apply SmoothSphericalEndInput.of_round_blowdown_rigidity
  intro H S P hB hdom e he s q Q₀ ht hmetric
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  obtain ⟨E⟩ := entropyFlatTangent_of_stationary S hB hdom he exists_smooth_source_cutoff s q ht
  obtain ⟨Q,hQ,hround⟩ := E.exists_measured_round_tangent ht hmetric
  have hiso := hr H S P hB hdom e he s q Q hQ hround
  have hH := S.isHConcentrated_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  have hI : Iic (s : ℝ) ⊆ P.times := fun _ ht =>
    hdom (mem_Iio.mpr ((mem_Iic.mp ht).trans_lt (P.subset s.2)))
  intro V hV
  exact ⟨Q,hround,tangentAtInfinity_isometric_of_sequential_isolation P.flow s q Q hI hH hround
    (MetricFlowPair.isTangentFlowAtInfinity_iff.mp hQ) hiso V
    (MetricFlowPair.isTangentFlowAtInfinity_iff.mp hV)⟩

end BryantBlueprint
