/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforward
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # The unique moving metric on the comparison open -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

/-- One tensor family with the prescribed two slots at every clock. -/
def nativeDiscPointTransport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace F U] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U]
    [IsManifold 𝓘(ℂ, F) ∞ V] (j : U → V)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) :
    Prop :=
  ∀ t, nativeDiscPointIsometry (g t) (h t) j

/-- Pull back a single prescribed family along the comparison map. -/
def nativeDiscMarkingPointtransportContract : Prop :=
  ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace F U] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U]
    [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space U] [T2Space V] [SigmaCompactSpace U]
    [SigmaCompactSpace V] (j : U → V), nativeDiscPointForward F j →
    ∀ h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V, ∃! g, nativeDiscPointTransport j h g

open DifferentialGeometry.Geometry.Metric

/-- Restrict the supplied metric to the exact open image before pulling
back. Its two tangent slots determine every member of the family. -/
theorem native_disc_marking_pointtransport : nativeDiscMarkingPointtransportContract := by
  intro F _ _ _ U V _ _ _ _ _ _ _ _ _ _ j hj h
  obtain ⟨-, D, e, -, he⟩ := hj
  let f : U ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ D :=
    ⟨e.toEquiv, SchwarzPotential.contMDiff_real_of_complex e.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex e.symm.contMDiff⟩
  let g := fun t => Diffeomorph.pullbackMetricCross ((h t).restrictOpen D) f
  have hg : nativeDiscPointTransport j h g := by
    rw [show j = (Subtype.val : D → V) ∘ f from (funext he).symm]
    intro t x v w
    unfold g
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
        (f.contMDiff.mdifferentiableAt (by decide)), mfderiv_subtype_val]
    rfl
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  funext t
  apply SmoothRiemannianMetric.ext_inner
  exact fun x v w => (hg' t x v w).trans (hg t x v w).symm

end DifferentialGeometry.PDE.RicciFlow
end
