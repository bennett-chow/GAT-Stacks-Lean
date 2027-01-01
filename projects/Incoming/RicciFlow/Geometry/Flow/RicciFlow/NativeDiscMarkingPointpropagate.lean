/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmonotone
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove

/-! # Sharp propagation across a dense open local isometry -/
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

/-- Unit Lipschitz propagation for every bounded continuous heat path
with the prescribed source on the given smooth positive-time flow. -/
def nativeDiscPointPropagation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ,
    (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf (S.family.metric s) x y) →
    ∀ u, nativeContinuousHeat S s T u → u s = f →
    ∀ t ∈ Ioo s T, ∀ x y, edist (u t x) (u t y) ≤ riemannianEDistOf (S.family.metric t) x y

/-- Restrict the actual path, then pass the distance inequality to the closure. -/
def nativeDiscMarkingPointpropagateContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [PreconnectedSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ)
    (i : U → V), IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i → DenseRange i →
    (∀ t ∈ Ioo 0 T, nativeDiscPointIsometry (S.family.metric t) (A.family.metric t) i) →
    (∀ t ∈ Ioo 0 T, ∀ x y, riemannianEDistOf (S.family.metric t) x y =
      riemannianEDistOf (A.family.metric t) (i x) (i y)) →
    nativeDiscPointPropagation S T → nativeDiscPointPropagation A T

open private heat_restrict from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove

/-- The exceptional set need not admit boundary data. The closed
distance inequality at a single later time extends by density. -/
theorem native_disc_marking_pointpropagate : nativeDiscMarkingPointpropagateContract := by
  intro F _ _ _ U _ _ _ _ _ _ V _ _ _ _ _ _ D S A T i hi hd hmetric hdist hprop
    s hs f hf u hu he t ht x y
  let j : C(U, V) := ⟨i, hi.contMDiff.continuous⟩
  have hp := hprop s hs (f.compContinuous j) (fun a b => by
    rw [hdist s hs]
    exact hf (i a) (i b)) _
    (heat_restrict S A i hi (fun r hr => hmetric r ⟨hs.1.trans hr.1, hr.2⟩) hu)
    (funext fun a => congrFun he (i a)) t ht
  have hc : Continuous (u t) := continuousOn_univ.mp
    (hu.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨⟨ht.1.le, ht.2⟩, mem_univ _⟩))
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace V := (A.family.metric t).toPseudoMetricSpace
  rw [← (A.family.metric t).toPseudoMetricSpace_edist]
  refine hd.induction_on₂ (p := fun a b => edist (u t a) (u t b) ≤ edist a b) ?_ ?_ x y
  · exact isClosed_le ((hc.comp continuous_fst).edist (hc.comp continuous_snd))
      (continuous_fst.edist continuous_snd)
  intro a b
  rw [(A.family.metric t).toPseudoMetricSpace_edist,
    ← hdist t ⟨hs.1.trans ht.1, ht.2⟩]
  exact hp a b

end DifferentialGeometry.PDE.RicciFlow
end
