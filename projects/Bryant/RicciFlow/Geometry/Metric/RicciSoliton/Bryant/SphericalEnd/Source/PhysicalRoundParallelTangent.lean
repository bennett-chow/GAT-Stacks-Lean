/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SupportedParallelTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalOrbifoldParallelSlices

/-! # A realized round tangent with original smooth comparisons on dense regular slices -/
noncomputable section
open Set Filter Function MeasureTheory Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection Bamler.SmoothFlow
open scoped NNReal ENNReal Topology ContDiff Manifold
universe u
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- The original round tangent and its supported representative at the same physical pole.
All original compact flows in the radius atlas come from the specified closed flow. -/
def HasRealizedRoundParallelTangent (S : ClosedFlowSource.{u})
    (P : MetricFlowPair.{u} (Iio (0 : ℝ))) (E : ℝ) : Prop :=
  ∃ (s : P.times) (p : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
    HasRoundThreeCylinderSlices Q ∧ P.IsTangentFlowAtInfinity s p Q ∧
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)), 0 ∈ e.times ∧
      let V := ofConjugateHeatFlowSupport μ
      P.IsTangentFlowAtInfinity s p V ∧ V.flow.IsFutureContinuous ∧
        V.flow.IsHConcentrated (bamlerHn 4) ∧ DenseParallelSlices V E ∧
        (∀ᵐ t : ℝ, t < 0 → ∀ (φ : V.flow.RegularChart), t ∈ φ.times → ∀ y : φ.Carrier,
          φ.dim = 4 ∧ metricScalarAt (φ.metric t) y = 6 / (-4 * t)) ∧
        ∃ (A : EntropyFlatTangent S V) (B : PhysicalSourceSlabs A.toPhysicalTangentSequence)
            (q : V.flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩) (D : B.RadiusAtlas q), D.HasFullKernelMeasure

private theorem realizedRoundParallelTangent_of_seed {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} {E : ℝ}
    (hseed : ∃ (s : P.times) (p : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
      P.IsTangentFlowAtInfinity s p Q ∧ HasRoundThreeCylinderSlices Q)
    (h : ∀ (s : P.times) (p : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
      P.IsTangentFlowAtInfinity s p Q → Nonempty (EntropyFlatTangent S Q) ∧
        ∀ᵐ t : ℝ, t < 0 → ∀ ht : t ∈ Q.times,
          HasNonconstantRegularParallelHeight Q.flow ⟨t, ht⟩ E) :
    HasRealizedRoundParallelTangent S P E := by
  obtain ⟨s, p, Q, hQ, hround⟩ := hseed
  obtain ⟨F, μ, e, he, ht, hf, hc, hd, A, _, B, q, D, hD⟩ :=
    ((h s p Q hQ).1.some).exists_supported_dense_parallel_tangent hQ
      (fun V hV => (h s p V hV).2)
  exact ⟨s, p, Q, hround, hQ, F, μ, e, he, ht, hf, hc, hd,
    ae_regularChart_curvature_of_round_representative hround e, A, B, q, D, hD⟩

theorem SmoothCylindricalModel.exists_realized_round_parallel_tangent
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) :
    ∃ E > 0, (∀ x, hamiltonEnergy g f x = E) ∧
    ∃ (S : ClosedFlowSource.{u}) (P : MetricFlowPair.{u} (Iio (0 : ℝ))),
      IsFiniteTimeBlowupPair S.flow P ∧
      ∃ (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom)),
        IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
          (fun _ u x => laplacian (LeviCivita g) g u x +
            g.inner x (gradFun g f x) (gradientFun g u x)) ∧
          HasRealizedRoundParallelTangent S P E := by
  obtain ⟨E, hE, hen, S, P, hB, hseed, hdom, e, he, h⟩ :=
    H.exists_physical_tangents_with_nonconstant_heights
  exact ⟨E, hE, hen, S, P, hB, hdom, e, he,
    realizedRoundParallelTangent_of_seed hseed (fun s p => (h s p).1)⟩

end BryantBlueprint

namespace BryantOrbifold
open BryantBlueprint

theorem CylindricalModel.exists_realized_round_parallel_tangent
    {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
    (H : CylindricalModel g f) :
    ∃ E > 0, (∀ x, g.scalar x + g.energy f x = E) ∧
    ∃ (S : ClosedFlowSource.{u}) (P : MetricFlowPair.{u} (Iio (0 : ℝ))),
      IsFiniteTimeBlowupPair S.flow P ∧
      ∃ (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates X (P.flow.restrict hdom)),
        IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
          (fun _ => driftedHeatOperator g f) ∧ HasRealizedRoundParallelTangent S P E := by
  obtain ⟨E, hE, hen, S, P, hB, hseed, hdom, e, he, h⟩ :=
    H.exists_physical_tangents_with_nonconstant_heights
  exact ⟨E, hE, hen, S, P, hB, hdom, e, he,
    realizedRoundParallelTangent_of_seed hseed (fun s p => (h s p).1)⟩

end BryantOrbifold
