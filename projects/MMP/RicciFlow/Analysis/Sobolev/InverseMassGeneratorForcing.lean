/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingVectorFirstOrderForcing
import RicciFlow.Analysis.Sobolev.MovingAdjointCoefficients
import RicciFlow.Analysis.Sobolev.InverseMassCovariantRegularity

/-! # Actual inverse-mass generator forcing -/
noncomputable section
universe uΩ
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.TensorMetric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual geometric formulas supply moving forcing without added coefficient regularity. -/
theorem inverse_mass_generator_forcing
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (hg : MetricFamilySmoothOn D g)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hΓ : ∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x))
    (hA : ∀ t x, (A t).val x = -vectorReconstructionAt x
      (Geometry.Connection.rawTensorConnLap (g t) 1 0
        (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
      ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x)
    (J : Set ℝ) (hJ : IsCompact J) (hJD : J ⊆ D.regular)
    (C B : ℝ) (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B) :
    movingVectorFirstOrderForcingContract.{uΩ, _, _, _} q g Γ A hb hconn := by
  obtain ⟨Γ₀, hΓ₀, hs, hΓs, _⟩ := inverse_mass_covariant_regularity q g D hg X
  have he : Γ₀ = Γ := by
    funext t
    ext x
    exact (hΓ₀ t x).trans (hΓ t x).symm
  subst Γ₀
  obtain ⟨G, hG, hGsupp, hGsmooth, _⟩ := compact_moving_vector_generator g D hg Γ hΓs
  have he : G = A := by
    funext t
    ext x
    exact (hG t x).trans (hA t x).symm
  subst G
  exact moving_vector_first_order_forcing q g D hg Γ A hΓs hGsmooth J hJ hJD
    (tsupport (X.val : ∀ x, TangentSpace I x))
    (compactlySupportedSmoothTangentSections_support X)
    (fun t _ => (hs t).subset) (fun t _ => (hGsupp t).trans (hs t).subset)
    C B hb hconn

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
