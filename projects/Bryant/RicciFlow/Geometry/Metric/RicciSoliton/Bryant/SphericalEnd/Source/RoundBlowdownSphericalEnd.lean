/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SmoothMarkedTangents
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterModelInput

/-! # The smooth spherical-end theorem from rigidity of blowdowns at the original seed pole -/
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

/-- The only remaining input is measured rigidity of the other tangent flows at the
pole of the given round seed. All overlapping centers, whole-link smooth limits,
end exhaustion, and normalized intrinsic spherical estimates follow. -/
def SmoothSphericalEndInput.of_round_blowdown_rigidity
    (hr : SmoothCylindricalModel g f → ∀ (S : ClosedFlowSource.{u})
      (P : MetricFlowPair.{u} (Iio (0 : ℝ))), IsFiniteTimeBlowupPair S.flow P →
      ∀ (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom)),
      IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
        (fun _ u x => laplacian (LeviCivita g) g u x +
          g.inner x (gradFun g f x) (gradientFun g u x)) →
      ∀ (s : P.times) (q : P.flow.Slice s) (Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))),
        P.IsTangentFlowAtInfinity s q Q₀ → HasRoundThreeCylinderSlices Q₀ →
        ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity s q Q →
          ∃ V, IsRoundShrinkingCylinder V ∧ Nonempty (Q.AEIsometry V)) :
    SmoothSphericalEndInput g f := by
  apply SmoothSphericalEndInput.ofOverlappingMarkedCenterLimits
  intro H
  obtain ⟨P,⟨S,hB⟩,⟨s,q,Q,hQ,hround⟩,hdom,e,he⟩ := H.limits
  let b : Iio (0 : ℝ) := ⟨s,P.subset s.2⟩
  let x := (e b).symm q
  apply H.overlapping_marked_limits_of_round_blowdowns hB hdom e he b x
  intro V hV
  have hq : e b x = q := (e b).apply_symm_apply q
  rw [hq] at hV
  exact hr H S P hB hdom e he s q Q hQ hround V hV

end BryantBlueprint
