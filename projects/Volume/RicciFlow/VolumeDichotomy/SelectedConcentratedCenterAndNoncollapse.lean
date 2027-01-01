/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceExhaustion
import RicciFlow.VolumeDichotomy.SelectedPresentation
import RicciFlow.VolumeDichotomy.OriginalCenterCurvatureJets

/-! # Spatial noncollapse and scalar-center capture on the selected concentrated limit -/

noncomputable section
open Function TopologicalSpace
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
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

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)


/-- Actual noncollapse on the canonical smooth realization of any entirely
regular slice of this single limit, with a constant independent of the slice. -/
theorem spatial_noncollapse_of_concentrated_exhaustion
    (hex : ClosedConcentratedRegularSliceExhaustion E N)
    {η : ℝ} (hη : ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {t : ℝ} (ht : t < h) (y : Z.limit.strictPast.Slice ⟨t, ht⟩)
    (hreg : ∀ z : Z.limit.strictPast.Slice ⟨t, ht⟩,
      Z.limit.strictPast.HasLocalDimension ⟨⟨t, ht⟩,z⟩ 4) :
    let B := goodSliceRealization Z.limit.strictPast ordConnected_Iio
      (show (Iio h).Nontrivial from
        ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
      ht 4 y hreg (Z.intrinsic _)
    ScalarBallNoncollapse B.model.metric (η / 8^4) := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  intro B
  let : MetrizableSpace B.model.M := Manifold.metrizableSpace (𝓡 4) B.model.M
  let : RegularSpace B.model.M := inferInstance
  let τ : Z.limit.limit.times := ⟨t,Z.limit.allTimes.ge ht.le⟩
  let ν := (Z.limit.limit.conjugate.probability τ : Measure (Z.limit.limit.flow.Slice τ))
  let mass := fun C : Set B.model.M => ν.real (B.identify '' C)
  have pos (x : B.model.M) (C : Set B.model.M) (hx : C ∈ 𝓝 x) : 0 < mass C := by
    have support : B.identify x ∈ ν.support := by
      rw [show ν.support = univ from Z.limit.limit.fullSupport τ]
      trivial
    have hm := (Measure.mem_support_iff_forall (μ := ν) _).1 support _
      (B.homeomorph.isOpenMap.image_mem_nhds hx)
    exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  exact W.noncollapse_of_regular_exhaustion μ hh ht _ hp hs p Z.core Z.buffer Z.domains Z.row
    Z.retained Z.limit.seq Z.limit.seq_strict.tendsto_atTop B.model.metric mass pos
    (fun x r => B.riemannianMetricComplete.closedEBall_isCompact x r)
    (hex W.source.dimension hh Z.entropyFloor Z.limit.limit Z.limit.allTimes
      Z.limit.futureContinuous Z.limit.pole (by simpa only [W.source.dimension] using
        (Z.limit.bounds _ Subset.rfl).concentrated)
      Z.presentation t ht y (Z.intrinsic _) hreg) hη

/-- At a regular zero slice the original centers converge inside one
comparison chart. Their limit in the complete four-manifold has scalar one. -/
theorem center_at_zero_of_concentrated_exhaustion
    (hex : ClosedConcentratedRegularSliceExhaustion E N) (hR : 0 < R)
    (y : Z.limit.strictPast.Slice ⟨0, hh⟩) (hreg : ∀ z : Z.limit.strictPast.Slice ⟨0, hh⟩,
      Z.limit.strictPast.HasLocalDimension ⟨⟨0, hh⟩,z⟩ 4) :
    let B := goodSliceRealization Z.limit.strictPast ordConnected_Iio
      (show (Iio h).Nontrivial from
        ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
      hh 4 y hreg (Z.intrinsic _)
    let τ : Z.limit.limit.times := ⟨0,Z.limit.allTimes.ge hh.le⟩
    let k := Z.limit.seq
    ∃ c : RegularSliceComparison B.model.metric B.model.basepoint
      (fun i => W.scalarPhysicalMetric (k i) (Z.row (k i)) (hp (k i)) 0)
      (fun i => W.scalarPhysicalMeasure (k i) (Z.row (k i)) (p (k i)) (hp (k i)) (hs (k i)) 0)
      (fun C => (Z.limit.limit.conjugate.probability τ : Measure (Z.limit.limit.flow.Slice τ)).real
        (B.identify '' C)), c.RepresentsScalarCenter
          (fun i => W.scalarPhysicalMap (k i) (Z.row (k i))
            (metricScalarAt g (p (k i))) (p (k i))) 1 := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  intro B τ k
  let D := Z.presentation
  let z (i : ℕ) := W.scalarPhysicalMap (k i) (Z.row (k i)) (metricScalarAt g (p (k i))) (p (k i))
  let : ∀ i, IsProbabilityMeasure (D.sliceKernel 0 i) := D.zero_kernel_probability
  have half := Z.limit.seq_strict.tendsto_atTop.eventually (Z.mass.mono fun n hi =>
    (W.centralMass_eq_physicalKernel n (Z.row n) hh (hp n) (hs n) (p n) R) ▸ hi)
  obtain ⟨A,hA,hmajor⟩ := exists_half_mass_edist_ball y (Z.limit.limit.conjugate.probability τ)
  have ball : B.identify '' riemannianClosedBallOf B.model.metric B.model.basepoint A =
      {v | edist y v ≤ ENNReal.ofReal A} := by
    ext v
    obtain ⟨u,rfl⟩ := B.identify.surjective v
    rw [B.identify.injective.mem_set_image]
    change riemannianEDistOf B.model.metric B.model.basepoint u ≤ ENNReal.ofReal A ↔
      edist y (B.identify u) ≤ ENNReal.ofReal A
    rw [← B.edist_eq]
    rw [show B.identify B.model.basepoint = y from B.identify.apply_symm_apply y]
  rw [← ball] at hmajor
  exact exists_center_of_exhausting_mass_comparison B.model.metric B.model.basepoint
    (B.riemannianMetricComplete.closedEBall_isCompact _) _ (D.sliceKernel 0) _
    ⟨A,hA,hmajor⟩
    (hex W.source.dimension hh Z.entropyFloor Z.limit.limit Z.limit.allTimes
      Z.limit.futureContinuous Z.limit.pole (by simpa only [W.source.dimension] using
        (Z.limit.bounds _ Subset.rfl).concentrated)
      D 0 hh y (Z.intrinsic _) hreg B.model.basepoint)
    z hR half (Z.normalized.comp Z.limit.seq_strict.tendsto_atTop)

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
