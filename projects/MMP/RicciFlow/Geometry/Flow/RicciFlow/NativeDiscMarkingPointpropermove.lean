/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropercompact
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCompletion

/-! # Completed volumes on the original regular locus -/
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

/-- The isometry between the two completed slices transports the
full physical volume, including balls centered at added points. -/
def nativeDiscPointProperMove {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace F U] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space U] [T2Space V] [SigmaCompactSpace U] [SigmaCompactSpace V]
    [ConnectedSpace U] [ConnectedSpace V] (j : U → V)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) : Prop :=
  nativeDiscPointProperCompact h T ∧
  ∀ t ∈ Ioo 0 T,
    letI : MeasurableSpace U := borel U
    letI : BorelSpace U := ⟨rfl⟩
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace U := (g t).toPseudoMetricSpace
    let : PseudoMetricSpace V := (h t).toPseudoMetricSpace
    letI : MeasurableSpace (Completion U) := borel _
    letI : MeasurableSpace (Completion V) := borel _
    let μ := riemannianVolumeMeasure 𝓘(ℝ, F) U (g t)
    let ν := riemannianVolumeMeasure 𝓘(ℝ, F) V (h t)
    Isometry j ∧ DenseRange j ∧ MeasurePreserving j μ ν ∧
    ∃! e : Completion U ≃ᵢ Completion V,
      (∀ x : U, e x = (j x : Completion V)) ∧
      (μ.map (fun x : U => (x : Completion U))).map e = ν.map (fun x : V => (x : Completion V))

/-- Use the same holomorphic open lift and tensor family at all clocks.
No regularity of the completion boundary is assumed. -/
def nativeDiscMarkingPointpropermoveContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace F U] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space U] [T2Space V] [SigmaCompactSpace U] [SigmaCompactSpace V]
    [ConnectedSpace U] [ConnectedSpace V] (j : U → V)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ),
    nativeDiscPointForward F j → nativeDiscPrincipalRange F (range j) →
    nativeDiscPointTransport j h g → nativeDiscPointProperCompact g T →
    nativeDiscPointProperMove j g h T

private lemma completed_mass {U V : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
    {j : U → V} {μ : Measure U} {ν : Measure V} (hj : MeasurePreserving j μ ν)
    (e : Completion U ≃ᵢ Completion V) (he : ∀ x : U, e x = (j x : Completion V)) :
    letI : MeasurableSpace (Completion U) := borel _
    letI : MeasurableSpace (Completion V) := borel _
    (μ.map (fun x : U => (x : Completion U))).map e = ν.map (fun x : V => (x : Completion V)) := by
  let : MeasurableSpace (Completion U) := borel _
  let : BorelSpace (Completion U) := ⟨rfl⟩
  let : MeasurableSpace (Completion V) := borel _
  let : BorelSpace (Completion V) := ⟨rfl⟩
  rw [Measure.map_map e.continuous.measurable (Completion.continuous_coe U).measurable,
    ← hj.map_eq, Measure.map_map (Completion.continuous_coe V).measurable hj.measurable]
  exact congrArg (fun f => μ.map f) (funext he)

/-- The isometry is forced by the lift on a dense set. Its inverse
transports arbitrary ball centers, while the constant stays fixed. -/
theorem native_disc_marking_pointpropermove : nativeDiscMarkingPointpropermoveContract := by
  intro F _ _ _ U V _ _ _ _ _ _ _ _ _ _ _ _ j g h T hf hp hg hcomp
  obtain ⟨_, D, f, _, hf⟩ := hf
  let e : U ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ D :=
    ⟨f.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff⟩
  have hj : j = (Subtype.val : D → V) ∘ e := (funext hf).symm
  have hl : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ j := by
    rw [hj]
    intro x
    exact (e.isLocalDiffeomorph x).comp 𝓘(ℝ, F) V (isLocalDiffeomorph_subtype_val D (e x))
  have hi : Function.Injective j := hj.symm ▸ (Subtype.val_injective.comp e.injective)
  have hrestore (t) := native_disc_marking_restore (g t) (h t) j hl hi hp (hg t)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  constructor
  · intro a ha
    obtain ⟨c, hc, hball⟩ := hcomp a ha
    refine ⟨c, hc, ?_⟩
    intro t ht
    let : PseudoMetricSpace U := (g t).toPseudoMetricSpace
    let : PseudoMetricSpace V := (h t).toPseudoMetricSpace
    let : MeasurableSpace (Completion U) := borel _
    let : BorelSpace (Completion U) := ⟨rfl⟩
    let : MeasurableSpace (Completion V) := borel _
    let : BorelSpace (Completion V) := ⟨rfl⟩
    obtain ⟨_, _, _, hm, E, hE, _⟩ := hrestore t
    obtain ⟨hfin, hK, _, hb⟩ := hball t ht
    have hm' := completed_mass hm E hE
    refine ⟨?_, E.toHomeomorph.compactSpace, ?_, ?_⟩
    · rw [← hm.map_eq]
      infer_instance
    · rw [Measure.map_apply (Completion.continuous_coe V).measurable MeasurableSet.univ,
        Set.preimage_univ]
    intro y r hr hr'
    rw [← hm', Measure.map_apply E.continuous.measurable Metric.isOpen_eball.measurableSet,
      E.preimage_eball]
    exact hb _ r hr hr'
  intro t _
  let : PseudoMetricSpace U := (g t).toPseudoMetricSpace
  let : PseudoMetricSpace V := (h t).toPseudoMetricSpace
  obtain ⟨hi, hd, _, hm, E, hE, hu⟩ := hrestore t
  exact ⟨hi, hd, hm, E, ⟨hE, completed_mass hm E hE⟩, fun f hf => hu f hf.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
