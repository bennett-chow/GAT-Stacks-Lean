/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PhysicalBufferRows
import RicciFlow.VolumeDichotomy.GlobalRegularComparison
import RicciFlow.VolumeDichotomy.PhysicalCurvatureRows

/-! # Original scalar-normalized centers on the complete regular slice -/
noncomputable section
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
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


/-- The closed central mass used in the diagonal theorem is the mass of the
same ball for the native distinguished conjugate measure. -/
theorem centralMass_eq_physicalKernel (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) {h q : ℝ} (hh : 0 < h) (hq : 0 < q) (hs : h ≤ q / 2) (p : M) (r : ℝ) :
    W.scalarCentralMass n i p hq hs r = (W.scalarPhysicalMeasure n i p hq hs 0).real
      (riemannianClosedBallOf (W.scalarPhysicalMetric n i hq 0)
        (W.scalarPhysicalMap n i q p) r) := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let V := scalarDiagonalTail W.source n q
  let g' := V.scalarRecanonicalMetric i hq
  let K := V.scalarDiagonalKernel i hq hs
  let z := W.scalarPhysicalMap n i q p
  let J := Icc (-((n : ℝ)+1)) h
  have ht : 0 ∈ J := ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],hh.le⟩
  have hb : h ∈ J := ⟨ht.1.trans hh.le,le_rfl⟩
  have hmeas := (isReproducingDensity_of_forall_isEvolvingHeatKernel
    (V.scalarDiagonalKernel_spec i hq hs)).measurable 0 ht h hb hh
  have he : timeKernel (sliceVolume g') K 0 h z = conjugateKernelMeasure g' K h z 0 := by
    ext C hC
    rw [timeKernel_of_lt _ _ hh,densityKernel_apply _ hmeas,conjugateKernelMeasure_of_lt _ _ hh,
      withDensity_apply _ hC]
  exact congrArg (fun m : Measure N => m.real (riemannianClosedBallOf (g' 0) z r)) he

/-- The scalar-normalized physical centers are represented by convergent
points of a single smooth chart of the canonical limit slice at zero. -/
theorem captures_physical_centers_of_regular_zero
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {h : ℝ} (hh : 0 < h) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hs : ∀ n, h ≤ q n / 2)
    (p : ℕ → M) (j : ℕ → ℕ) {r b : ℝ} (hr : 0 < r)
    (hN : ∀ᶠ n in atTop, b ≤ W.scalarPoleNash n (j n) (p n) (hq n) (hs n))
    (hmass : ∀ᶠ n in atTop, 1 / 2 ≤ W.scalarCentralMass n (j n) (p n) (hq n) (hs n) r)
    (hscal : Tendsto (fun n => metricScalarAt (W.scalarPhysicalMetric n (j n) (hq n) 0)
      (W.scalarPhysicalMap n (j n) (q n) (p n))) atTop (𝓝 1))
    (X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => W.scalarClosedPair n (j n) (p n) (hq n) hh.le (hs n)))
    (hintr : X.strictPast.IsIntrinsic) (y : X.strictPast.Slice ⟨0, hh⟩)
    (hreg : ∀ z : X.strictPast.Slice ⟨0, hh⟩, X.strictPast.HasLocalDimension ⟨⟨0, hh⟩,z⟩ 4) :
    let R := goodSliceRealization X.strictPast ordConnected_Iio
      (show (Iio h).Nontrivial from
        ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
      hh 4 y hreg (hintr _)
    let τ : X.limit.times := ⟨0,X.allTimes.ge hh.le⟩
    let k := X.seq
    ∃ (c : RegularSliceComparison R.model.metric R.model.basepoint
      (fun i => W.scalarPhysicalMetric (k i) (j (k i)) (hq (k i)) 0)
      (fun i => W.scalarPhysicalMeasure (k i) (j (k i)) (p (k i)) (hq (k i)) (hs (k i)) 0)
      (fun C => (X.limit.conjugate.probability τ : Measure (X.limit.flow.Slice τ)).real
        (R.identify '' C))),
      c.RepresentsScalarCenter (fun i => W.scalarPhysicalMap (k i) (j (k i))
        (q (k i)) (p (k i))) 1 := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  intro R τ k
  let D := X.closedNoncollapsedPresentation hh.le
    (fun n => W.scalarPhysicalMetric n (j n) (hq n))
    (fun n => (scalarDiagonalTail W.source n (q n)).scalarRecanonicalRicciFlowOn
      (n := n) (j n) (hq n) (hs n) le_rfl) (fun n => W.scalarPhysicalMap n (j n) (q n) (p n)) b hN
  have hm := X.seq_strict.tendsto_atTop.eventually (hmass.mono fun n hi =>
    (W.centralMass_eq_physicalKernel n (j n) hh (hq n) (hs n) (p n) r) ▸ hi)
  exact D.captures_zero_center W.source.dimension hex hh X.allTimes X.futureContinuous X.pole
    (fun i => W.scalarPhysicalMap (k i) (j (k i)) (q (k i)) (p (k i))) hr hm
    (hscal.comp X.seq_strict.tendsto_atTop) y (hintr _) hreg

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
