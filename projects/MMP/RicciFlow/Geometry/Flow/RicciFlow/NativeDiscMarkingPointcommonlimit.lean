/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrowvariation
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowDifference
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgaporder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompactTwist
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # A common intrinsic realization of the incoming marked limit -/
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

/-- One homeomorphism realizes the heat limit, ordered supremum, proper
marked distortion and physical variation. Its comparison with any other
marked realization of the same gaps is a unique marked isometry. -/
def nativeDiscPointCommonLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] [T2Space V] [ConnectedSpace V] [MeasurableSpace V]
    {N : Type*} [TopologicalSpace N] {W Z : Type*} [MetricSpace Z]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) (p : V → N)
    (G : ℝ → N → N → ℝ) (μ : ℝ → Measure V) (k : ∀ s, N → Lp ℝ 2 (μ s))
    (j : W → Z) (q : W → N) : Prop :=
  ∃ _ : CompactSpace Z, ∃ _ : Nonempty Z,
  ∃ e : Z ≃ₜ N, (∀ w, e (j w) = q w) ∧
    (∀ u : Z → N, Continuous u → (∀ w, u (j w) = q w) → u = e) ∧
    let D := fun y z => dist (e.symm y) (e.symm z)
    let δ_in := fun y z => limUnder (𝓝[<] T) (fun s => G s y z)
    D = δ_in ∧
    TendstoUniformly (fun s (a : N × N) => G s a.1 a.2) (fun a => D a.1 a.2) (𝓝[<] T) ∧
    nativeDiscPointOrdered T G D ∧ nativeDiscPointJoint g T p e G ∧
    nativeDiscPointRowVariation μ k T D ∧
    ∀ {W' Z' : Type} [MetricSpace Z'] (i : W' → Z') (r : W' → N),
      nativeDiscMarkedLimit i r T G → ∃! u : Z' ≃ᵢ Z, ∀ w, e (u (i w)) = r w

/-- The target metric is determined by the actual gap functions. The
proper completion is kept fixed while its terminal comparison changes. -/
def nativeDiscMarkingPointcommonlimitContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [ConnectedSpace V] [MeasurableSpace V]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {N : Type*} [TopologicalSpace N]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) (p : V → N)
    (e : X ≃ₜ N) (G : ℝ → N → N → ℝ) (μ : ℝ → Measure V) (k : ∀ s, N → Lp ℝ 2 (μ s)),
    nativeDiscPointJoint g T p e G →
    nativeDiscPointOrdered T G (fun y z => dist (e.symm y) (e.symm z)) →
    nativeDiscPointRowVariation μ k T (fun y z => dist (e.symm y) (e.symm z)) →
    ∀ {W Z : Type*} [MetricSpace Z] (j : W → Z) (q : W → N),
      nativeDiscMarkedLimit j q T G → nativeDiscPointCommonLimit g T p G μ k j q

/-- The distance on the target comes from the same limiting functions
for both realizations. The proper marking therefore works unchanged. -/
theorem native_disc_marking_pointcommonlimit : nativeDiscMarkingPointcommonlimitContract := by
  intro F _ _ _ V _ _ _ _ _ _ X _ _ _ N _ g T p e G μ k hj ho hv W Z _ j q h
  obtain ⟨b, hb, hu, hlim, hδ, _⟩ := h
  have hn : CompactSpace N := e.compactSpace
  have hz : CompactSpace Z := b.symm.compactSpace
  have hnz : Nonempty Z := Nonempty.map (b.symm ∘ e) inferInstance
  have hd : (fun y z => dist (e.symm y) (e.symm z)) =
      (fun y z => dist (b.symm y) (b.symm z)) := hj.1.trans hδ.symm
  refine ⟨hz, hnz, b, hb, hu, hδ, hlim, hd ▸ ho, ?_, hd ▸ hv, ?_⟩
  · refine ⟨hδ, ?_⟩
    intro ε hε
    filter_upwards [hj.2 ε hε] with t ht
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g t).toPseudoMetricSpace
    let Y := Completion V
    let : Nonempty Y := Nonempty.map (fun x : V => (x : Y)) inferInstance
    obtain ⟨hc, m, hm, hp, hs, hm', hmax, hε', hle, _, hf, hg⟩ := ht
    let : CompactSpace Y := hc
    have hdist (x y : Y) :
        dist (e.symm (m x)) (e.symm (m y)) = dist (b.symm (m x)) (b.symm (m y)) :=
      congrFun (congrFun hd (m x)) (m y)
    refine ⟨hc, m, hm, hp, hs, hm', ?_⟩
    dsimp only at hmax hε' hle hf ⊢
    simp only [hdist] at hmax hε' hle hf
    refine ⟨hmax, hε', hle, ?_, hf, hg⟩
    exact ghDist_le_of_surjective_distortion (f := b.symm ∘ m) (b.symm.surjective.comp hs) hle
  intro W' Z' _ i r hr
  obtain ⟨a, ha, ha', _, hδ', _⟩ := hr
  let u : Z' ≃ Z := a.toEquiv.trans b.symm.toEquiv
  have hi : Isometry u := by
    refine Isometry.of_dist_eq fun x y => ?_
    have heq := congrFun (congrFun (hδ.trans hδ'.symm) (a x)) (a y)
    change dist (b.symm (a x)) (b.symm (a y)) = dist x y
    simpa only [Homeomorph.symm_apply_apply] using heq
  let f : Z' ≃ᵢ Z := ⟨u, hi⟩
  have he (x) : b (f x) = a x := b.apply_symm_apply _
  refine ⟨f, fun w => (he _).trans (ha w), ?_⟩
  intro v hmark
  have hu' := ha' (b ∘ v) (b.continuous.comp v.continuous) hmark
  ext x
  exact b.injective ((congrFun hu' x).trans (he x).symm)

end DifferentialGeometry.PDE.RicciFlow
end
