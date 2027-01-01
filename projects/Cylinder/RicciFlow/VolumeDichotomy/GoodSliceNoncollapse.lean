/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PhysicalBufferRows
import RicciFlow.VolumeDichotomy.GlobalRegularComparison
import RicciFlow.VolumeDichotomy.PhysicalCurvatureRows
import RicciFlow.VolumeDichotomy.BufferedSpatialNoncollapse

/-! # Scalar-ball noncollapse on the canonical complete smooth slices -/
noncomputable section
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open TopologicalSpace
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace CandidateCanonicalLimitWitness



/-- The same constant gives scalar-controlled-ball noncollapse on each entirely
regular strict-past slice of the actual noncollapsed ancient limit. -/
theorem good_slices_scalar_noncollapse
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (μ : M → ℝ → Measure M)
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {h : ℝ} (hh : 0 < h) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hs : ∀ n, h ≤ q n / 2)
    (p : ℕ → M) (K U : ℕ → Set M) (hKU : ModelBufferDomains hn (h := h) q hq p K U)
    (j : ℕ → ℕ) (hret : ∀ᶠ n in atTop,
      W.retainsScalarBuffer μ n (j n) (p n) (hq n) (hs n) (K n) (U n) ∧
      W.retainsScalarCurvature n (j n) (closure (U n)) (hq n) h ∧
      W.retainsPhysicalMetric n (j n) (closure (U n)) (hq n) h)
    {b : ℝ} (hN : ∀ᶠ n in atTop, b ≤ W.scalarPoleNash n (j n) (p n) (hq n) (hs n))
    {η : ℝ} (hnc : ∀ s < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn s) η)
    (X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => W.scalarClosedPair n (j n) (p n) (hq n) hh.le (hs n)))
    {t : ℝ} (ht : t < h) (hintr : X.strictPast.IsIntrinsicAt ⟨t, ht⟩)
    (y : X.strictPast.Slice ⟨t, ht⟩)
    (hreg : ∀ z : X.strictPast.Slice ⟨t, ht⟩, X.strictPast.HasLocalDimension ⟨⟨t, ht⟩,z⟩ 4) :
    let R := goodSliceRealization X.strictPast ordConnected_Iio
      (show (Iio h).Nontrivial from
        ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
      ht 4 y hreg hintr
    ScalarBallNoncollapse R.model.metric (η / 8^4) := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  intro R
  let : MetrizableSpace R.model.M := Manifold.metrizableSpace (𝓡 4) R.model.M
  let : RegularSpace R.model.M := inferInstance
  let D := X.closedNoncollapsedPresentation hh.le
    (fun n => W.scalarPhysicalMetric n (j n) (hq n))
    (fun n => (scalarDiagonalTail W.source n (q n)).scalarRecanonicalRicciFlowOn
      (n := n) (j n) (hq n) (hs n) le_rfl) (fun n => W.scalarPhysicalMap n (j n) (q n) (p n)) b hN
  let τ : X.limit.times := ⟨t,X.allTimes.ge ht.le⟩
  let ν := (X.limit.conjugate.probability τ : Measure (X.limit.flow.Slice τ))
  let mass := fun C : Set R.model.M => ν.real (R.identify '' C)
  have hpos (x : R.model.M) (C : Set R.model.M) (hx : C ∈ 𝓝 x) : 0 < mass C := by
    have hp : R.identify x ∈ ν.support := by
      rw [show ν.support = univ from X.limit.fullSupport τ]
      trivial
    have hm := (Measure.mem_support_iff_forall (μ := ν) _).1 hp _
      (R.homeomorph.isOpenMap.image_mem_nhds hx)
    exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  exact W.noncollapse_of_regular_exhaustion μ hh ht q hq hs p K U hKU j hret X.seq
    X.seq_strict.tendsto_atTop R.model.metric mass hpos
    (fun x r => R.riemannianMetricComplete.closedEBall_isCompact x r)
    (hex W.source.dimension hh b X.limit X.allTimes X.futureContinuous X.pole D t ht y hintr hreg)
    hnc

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
