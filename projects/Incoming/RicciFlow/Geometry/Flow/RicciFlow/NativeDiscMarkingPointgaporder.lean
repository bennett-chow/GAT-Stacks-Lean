/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropagate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove

/-! # Ordered heat gaps for the full regular evolution -/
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

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- All continuous markings agreeing with the regular data give the
same increasing supremum, pointwise even at singular pairs. -/
def nativeDiscPointGapOrder {W Z N : Type*} [PseudoMetricSpace Z] [TopologicalSpace N]
    (j : W → Z) (q : W → N) (T : ℝ) (G : ℝ → N → N → ℝ) : Prop :=
  ∀ e : Z ≃ₜ N, (∀ x, e (j x) = q x) →
    nativeDiscPointOrdered T G (fun y z => dist (e.symm y) (e.symm z))

/-- Transfer proper unit propagation to the actual marked family of rows. -/
def nativeDiscMarkingPointgaporderContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ), 0 < T →
    nativeDiscPointPropagation S T → nativeDiscPointProperCompact S.family.metric T →
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    ∀ {N : Type*} [TopologicalSpace N] (μ : ℝ → Measure V) (k : ∀ s, N → Lp ℝ 2 (μ s))
      (P : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ), nativeDiscHeatEvolution S T P →
    (∀ a ∈ Ioo 0 T, ∀ z, nativeFixedPoleHeat a T (fun s => nativeRowMeasure (μ s) (k s z)) P) →
    (∀ s ∈ Ioo 0 T, let : PseudoMetricSpace V := (S.family.metric s).toPseudoMetricSpace
      nativeDiscPointDualGap (μ s) (k s)) →
    let G := fun s y z =>
      let : PseudoMetricSpace V := (S.family.metric s).toPseudoMetricSpace
      nativeDiscCompletedGap (nativeRowMeasure (μ s) (k s y)) (nativeRowMeasure (μ s) (k s z))
    ∀ {W Z : Type*} [PseudoMetricSpace Z] (j : W → Z) (q : W → N),
      nativeDiscMarkedLimit j q T G → nativeDiscPointGapOrder j q T G

/-- The earlier maximum is tested on the chosen evolution. Uniqueness
of the marking identifies the supremum for any agreeing homeomorphism. -/
theorem native_disc_marking_pointgaporder : nativeDiscMarkingPointgaporderContract := by
  intro F _ _ _ V _ _ _ _ _ _ D S T ht hp hc l N _ μ k P he hr hd G W Z _ j q hm
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  obtain ⟨e, _, hu, hl, _⟩ := hm
  intro a ha
  have heq : a = e := Homeomorph.ext (congrFun (hu a a.continuous ha))
  subst a
  refine native_disc_marking_pointmonotone S.family.metric T μ k P ht hr ?_ ?_ _
    (fun y z => hl.tendsto_at (y, z))
  · intro s hs
    obtain ⟨_, _, hv⟩ := hc s hs
    exact ⟨(hv s ⟨le_rfl, hs.2⟩).2.1, hd s hs⟩
  intro s hs f hf
  exact hp s hs f hf _ (he s hs f).1 (by rw [(he s hs f).2])

end DifferentialGeometry.PDE.RicciFlow
end
