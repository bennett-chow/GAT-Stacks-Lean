/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointshort
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatflow

/-! # Canonical source marking at a proper clock -/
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

/-- The actual completion of a proper metric, with a unique homeomorphism
extending the indicated map on its original carrier. -/
def nativeDiscPointStop {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {U : Type*} [TopologicalSpace U] [ChartedSpace F U]
    [IsManifold 𝓘(ℝ, F) ∞ U] [T2Space U] [PreconnectedSpace U]
    {N : Type*} [TopologicalSpace N] (h : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (q : U → N) : Prop :=
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace U := h.toPseudoMetricSpace
  ∃! e : Completion U ≃ₜ N, ∀ x : U, e x = q x

/-- Identify the stopped metric by continuity and descend the terminal marking. -/
def nativeDiscMarkingPointstopContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [PreconnectedSpace U]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) (T s : ℝ),
    nativeDiscJointMetric g T → s ∈ Ioo 0 T →
    ∀ (W : TopologicalSpace.Opens U) [PreconnectedSpace W]
      (k : SmoothRiemannianMetric 𝓘(ℝ, F) W) {N : Type*} [TopologicalSpace N] [T2Space N]
      (q : U → N),
      Function.Surjective (Subtype.val : W → U) →
      nativeDiscPointMetricLimit g s W k →
      (let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
       let : PseudoMetricSpace W := ((g s).restrictOpen W).toPseudoMetricSpace
       let Z := Completion W
       let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
       let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
       ∃ e : Z ≃ᵢ Completion U, ∀ x : W, e (x : Z) = (x.val : Completion U)) →
      (let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
       let : PseudoMetricSpace W := k.toPseudoMetricSpace
       ∃ e : Completion W ≃ₜ N, ∀ x : W, e x = q x.val) →
      k = (g s).restrictOpen W ∧ nativeDiscPointStop (g s) q

/-- The time limit along the stopped interval is taken at an interior
point of the original solution. Compare on fixed tangent vectors. -/
theorem native_disc_marking_pointstop : nativeDiscMarkingPointstopContract := by
  intro F _ _ _ U _ _ _ _ _ _ g T s hj hs W _ k N _ _ q honto hlim hi hm
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let D := RealTimeInterval.openInterval 0 T s hs
  have hd := metricFamilySmoothOn_of_contMDiffOn D g hj
  have he : k = (g s).restrictOpen W := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    apply tendsto_nhds_unique (hlim x v w)
    simp only [SmoothRiemannianMetric.restrictOpen_inner]
    exact (hd.hasDerivAt_inner (t := s) hs x.val _ _).continuousAt.continuousWithinAt
  refine ⟨he, ?_⟩
  subst k
  let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace W := ((g s).restrictOpen W).toPseudoMetricSpace
  let Z := Completion W
  obtain ⟨m, hm⟩ := hm
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
  obtain ⟨e, he⟩ := hi
  let a := e.symm.toHomeomorph.trans m
  have ha (y : U) : a y = q y := by
    obtain ⟨x, rfl⟩ := honto y
    change m (e.symm (x.val : Completion U)) = q x.val
    rw [← he x, e.symm_apply_apply, hm]
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact Homeomorph.ext (congrFun (Completion.denseRange_coe.equalizer b.continuous a.continuous
    ((funext hb).trans (funext ha).symm)))

end DifferentialGeometry.PDE.RicciFlow
end
