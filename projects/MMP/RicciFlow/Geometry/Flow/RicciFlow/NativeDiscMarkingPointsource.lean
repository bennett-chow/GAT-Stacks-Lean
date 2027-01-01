/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstop
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcomposition
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropermove
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmarkedcurve

/-! # Proper source and contraction on the full regular carrier -/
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

/-- On each proper completion the source identification and the contraction
are both forced by their values on the original regular space. -/
def nativeDiscPointSource {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] [T2Space V] [ConnectedSpace V]
    {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) (p : V → X) (r : X → N) : Prop :=
  ∀ s ∈ Ioo 0 T,
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
    let Z := Completion V
    ∃ e : Z ≃ₜ X, (∀ x : V, e x = p x) ∧
      (∀ u : Z → X, Continuous u → (∀ x : V, u x = p x) → u = e) ∧
      nativeDiscPointConnectedMap (r ∘ e) ∧
      (∀ m : Z → N, Continuous m → (∀ x : V, m x = r (p x)) → m = r ∘ e)

/-- The dense metric transfer and the compact case, for all proper clocks. -/
def nativeDiscMarkingPointsourceContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [ConnectedSpace V]
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ),
    (∀ [SigmaCompactSpace V]
      {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
      [T2Space U] [SigmaCompactSpace U] [ConnectedSpace U]
      {X N : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace N] [T2Space N]
      (j : U → V) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U)
      (p : V → X) (r : X → N),
      nativeDiscPointProperMove j g h T → Continuous p → nativeDiscPointConnectedMap r →
      (∀ s ∈ Ioo 0 T, nativeDiscPointStop (g s) (p ∘ j)) →
      nativeDiscPointSource h T p r) ∧
    ∀ [CompactSpace V] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
      (q : V → Y) (e : V ≃ₜ Y), (∀ x, e x = q x) → nativeDiscPointSource h T id q

open private compact_mark from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmarkedcurve

private lemma actual_contraction {V X N : Type*} [PseudoMetricSpace V]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace N] [T2Space N]
    (p : V → X) (r : X → N) (hr : nativeDiscPointConnectedMap r)
    (e : Completion V ≃ₜ X) (he : ∀ x : V, e x = p x) :
    (∀ u : Completion V → X, Continuous u → (∀ x : V, u x = p x) → u = e) ∧
    nativeDiscPointConnectedMap (r ∘ e) ∧
    (∀ m : Completion V → N, Continuous m → (∀ x : V, m x = r (p x)) → m = r ∘ e) := by
  refine ⟨fun u hu h => Completion.denseRange_coe.equalizer hu e.continuous
    (funext fun x => (h x).trans (he x).symm), ⟨hr.1.comp e.continuous, ?_⟩, ?_⟩
  · intro y
    rw [Set.preimage_comp]
    exact e.isConnected_preimage.mpr (hr.2 y)
  intro m hm h
  exact Completion.denseRange_coe.equalizer hm (hr.1.comp e.continuous)
    (funext fun x => (h x).trans (congrArg r (he x).symm))

/-- The proper isometry gives the identification first on the dense image.
On a compact curve the original carrier itself is complete. -/
theorem native_disc_marking_pointsource : nativeDiscMarkingPointsourceContract := by
  intro F _ _ _ V _ _ _ _ _ h T
  constructor
  · intro _ U _ _ _ _ _ _ X N _ _ _ _ j g p r hmove hp hr hs s ht
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
    let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
    obtain ⟨_, hd, _, e, ⟨he, _⟩, _⟩ := hmove.2 s ht
    obtain ⟨a, ha, _⟩ := hs s ht
    let b := e.symm.toHomeomorph.trans a
    have hb : b ∘ ((↑) : V → Completion V) = p := by
      apply hd.equalizer (b.continuous.comp (Completion.continuous_coe V)) hp
      funext x
      change a (e.symm (j x : Completion V)) = p (j x)
      rw [← he x, e.symm_apply_apply]
      exact ha x
    exact ⟨b, congrFun hb, actual_contraction p r hr b (congrFun hb)⟩
  intro _ Y _ _ q e he s _
  let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
  obtain ⟨a, ha⟩ := compact_mark (Y := V)
  have hb (x : V) : a.symm (x : Completion V) = id x := by
    rw [← ha, a.symm_apply_apply]
    rfl
  have hq : nativeDiscPointConnectedMap q := by
    rw [← show ⇑e = q from funext he]
    exact ⟨e.continuous, fun _ => e.isConnected_preimage.mpr isConnected_singleton⟩
  exact ⟨a.symm, hb, actual_contraction id q hq a.symm hb⟩

end DifferentialGeometry.PDE.RicciFlow
end
