/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompactsharp
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz

/-! # The proper curve rows for every agreeing evolution -/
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

/-- The very same physical density classes work for every evolution
solving the heat equation and with the prescribed initial trace. -/
def nativeDiscPointCurveOrder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    {N : Type*} [TopologicalSpace N] (q : Y → N) (T : ℝ) :
    letI : MeasurableSpace Y := borel Y
    ∀ μ : ℝ → Measure Y, (∀ s, N → Lp ℝ 2 (μ s)) → Prop :=
  letI : MeasurableSpace Y := borel Y
  fun μ k => ∀ R, nativeDiscHeatEvolution S T R →
    nativeDiscPointRows μ q T R k ∧
    ∀ s ∈ Ioo 0 T, let : PseudoMetricSpace Y := (S.family.metric s).toPseudoMetricSpace
      nativeDiscPointProbability (μ s) q id T (R s) (k s) ∧ nativeDiscPointDualGap (μ s) (k s)

/-- Compactness, uniqueness of the original heat and the same marked
limit give the increasing intrinsic supremum. -/
def nativeDiscMarkingPointcurveorderContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (T : ℝ), 0 < T → nativeDiscPointPropagation S T →
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    ∀ {N : Type*} [TopologicalSpace N] (q : Y → N), DenseRange q →
    ∀ (μ : ℝ → Measure Y) (k : ∀ s, N → Lp ℝ 2 (μ s)) P,
      nativeDiscPointHeat S T P → nativeDiscPointRows μ q T P k →
      nativeDiscPointCurveOrder S q T μ k ∧
      let G := fun s y z =>
        let : PseudoMetricSpace Y := (S.family.metric s).toPseudoMetricSpace
        nativeDiscCompletedGap (nativeRowMeasure (μ s) (k s y)) (nativeRowMeasure (μ s) (k s z))
      ∀ h : SmoothRiemannianMetric 𝓘(ℝ, F) Y,
        let : PseudoMetricSpace Y := h.toPseudoMetricSpace
        let j := fun y : Y => (y : Completion Y)
        nativeDiscMarkedLimit j q T G → nativeDiscPointGapOrder j q T G

private lemma compact_completion {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y] :
    CompactSpace (Completion Y) := by
  have h := isCompact_range (Completion.continuous_coe Y)
  constructor
  rw [← (Completion.denseRange_coe (α := Y)).closure_range, h.isClosed.closure_eq]
  exact h

/-- Compare paths only at clocks where both evolutions are actually
prescribed. No equality of their totalized values outside the interval
is needed to transfer uniqueness or the least upper bound. -/
theorem native_disc_marking_pointcurveorder : nativeDiscMarkingPointcurveorderContract := by
  intro F _ _ _ Y _ _ _ _ _ _ D S T ht hs N _ q hq μ k P hp hk
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hrows : nativeDiscPointCurveOrder S q T μ k := by
    intro R hR
    have he (s) (h : s ∈ Ioo 0 T) (f) (t) (ht' : t ∈ Ico s T) :
        P s t f = R s t f := by
      apply BoundedContinuousFunction.ext
      exact hp.2.2.1 s h f _ (hR s h f).1 (by rw [(hR s h f).2]) t ht'
    have htr (s) (h : s ∈ Ioo 0 T) (l) :
        nativeDiscRowTrace (μ s) q id T (P s) l ↔ nativeDiscRowTrace (μ s) q id T (R s) l := by
      unfold nativeDiscRowTrace
      refine and_congr_right fun _ => forall_congr' fun f => ?_
      refine and_congr_right fun _ => forall_congr' fun x => tendsto_congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h.2] with t ht'
      exact congrArg (fun g : Y →ᵇ ℝ => g (id x)) (he s h f t ⟨ht'.1.le, ht'.2⟩)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s h
      have H := hk.1 s h
      exact ⟨(htr s h _).mp H.1, fun l hl => H.2.1 l ((htr s h l).mpr hl), H.2.2⟩
    · intro a ha z
      refine ⟨(hk.2 a ha z).1, ?_⟩
      intro s h t h' f
      rw [← he s ⟨ha.1.trans_le h.1, h.2⟩ f t ⟨h'.1.le, h'.2⟩]
      exact (hk.2 a ha z).2 s h t h' f
    intro s h
    let : PseudoMetricSpace Y := (S.family.metric s).toPseudoMetricSpace
    have : CompactSpace (Completion Y) := compact_completion
    have H := native_disc_marking_pointprobability (μ s) q id T (R s) (k s) hq
      ((htr s h _).mp (hk.1 s h).1)
    rcases isEmpty_or_nonempty N with hN | hN
    · exact ⟨H, fun _ _ y => isEmptyElim y, continuous_iff_continuousAt.mpr
        (fun p => isEmptyElim p.1),
        fun y => isEmptyElim y⟩
    have : Nonempty Y := hq.nonempty
    exact ⟨H, native_disc_marking_pointdualgap (μ s) q id T (R s) (k s) H⟩
  refine ⟨hrows, ?_⟩
  intro G h l j hm e he
  obtain ⟨a, _, hu, hl, _⟩ := hm
  have heq : e = a := Homeomorph.ext (congrFun (hu e e.continuous he))
  subst e
  refine native_disc_marking_pointmonotone S.family.metric T μ k P ht hk.2 ?_ ?_ _
    (fun y z => hl.tendsto_at (y, z))
  · intro s hr
    let : PseudoMetricSpace Y := (S.family.metric s).toPseudoMetricSpace
    exact ⟨compact_completion, ((hrows P hp.1).2 s hr).2⟩
  intro s hr f hf
  exact hs s hr f hf _ (hp.1 s hr f).1 (by rw [(hp.1 s hr f).2])

end DifferentialGeometry.PDE.RicciFlow
end
