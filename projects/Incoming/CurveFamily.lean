/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the incoming curve comparison.
-/
import IncomingFamily
import OneSideEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveorder

/-! # The heat formula and marked family on the incoming curve

The source is the whole curve Y. In the curve application X is the
completion for the smooth terminal metric and j its canonical inclusion.
The same rows give both extrema in the incoming heat formula.
-/

open Set Filter Metric GromovHausdorff MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

universe u

attribute [local instance] ComplexManifold.realIsManifold

/-- Use the source, heat, gap order and joint witnesses of ordinary_curve_application.
The signed time is t = s - T. The graph estimates apply at every proper time. -/
theorem curve_marked_family {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type u} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    {N : Type*} [TopologicalSpace N] (q : Y → N)
    {I : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) I)
    {T : ℝ} (hT : 0 < T) (source : nativeDiscPointSource S.family.metric T id q)
    {P : ℝ → ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ} (heat : nativeDiscPointHeat S T P) :
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let g := S.family.metric
    let μ := fun s => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g s)
    ∀ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointCurveOrder S q T μ k →
    let ν := fun s y => nativeRowMeasure (μ s) (k s y)
    let G := fun s y z =>
      let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (ν s y) (ν s z)
    ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] (j : Y → X),
      nativeDiscPointGapOrder j q T G →
    ∀ e : X ≃ₜ N, (∀ y, e (j y) = q y) → nativeDiscPointJoint g T q e G →
    (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (dist (e.symm y) (e.symm z))) ∧
    (∀ s ∈ Ioo 0 T,
      let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
      let C := UniformSpace.Completion Y
      letI : MeasurableSpace C := borel C
      let ρ := fun y => (ν s y).map (fun x : Y => (x : C))
      ∀ y z, IsGreatest {a : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
        |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = a} (G s y z)) ∧
    ∃ L : ℝ → Slice.{u} X, (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) id q e (L t)) ∧
      let π := fun t => (L t).map
      let E := graphError π
      let H := fun t => ghDist (L t).space X
      let R := fun t => ⨆ y, diam ((π t) ⁻¹' {y})
      markedAt π (𝓝[<] 0) ∧ (∀ t, H t ≤ E t / 2 ∧ R t ≤ E t) ∧
        Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H (𝓝[<] 0) (𝓝 0) ∧
        Tendsto R (𝓝[<] 0) (𝓝 0) := by
  intro g μ k order ν G X _ _ _ j gap e he joint
  refine ⟨fun y z => (gap e he y z).2.1, ?_, ?_⟩
  · intro s hs
    have dual := ((order P heat.1).2 s hs).2
    exact fun y z => (dual.2.2 y z).1
  obtain ⟨L, rep, marked⟩ := (incoming_family g T hT id q e G source joint).2
  exact ⟨L, rep, marked, one_side_estimates (fun t => (L t).map) (fun t => (L t).onto)
    (𝓝[<] 0) marked⟩

end MMPCheck
