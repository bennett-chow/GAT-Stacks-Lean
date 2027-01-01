/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenterCaptureByMass
import RicciFlow.VolumeDichotomy.TangentGoodSlice
import RicciFlow.VolumeDichotomy.TangentSliceTopology
import RicciFlow.VolumeDichotomy.ClosedLimitIntrinsic

/-! # Recovering a closed center in the canonical smooth time-zero slice -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : BorelSpace P.M := ⟨rfl⟩

/-- Native slice probabilities are exhausted by increasing finite-radius closed balls. -/
theorem exists_half_mass_edist_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (p : X) (ν : ProbabilityMeasure X) :
    ∃ A : ℝ, 0 < A ∧ 1 / 2 < (ν : Measure X).real {y | edist p y ≤ ENNReal.ofReal A} := by
  let K := fun n : ℕ => {y : X | edist p y ≤ ENNReal.ofReal ((n:ℝ)+1)}
  have hmono : Monotone K := fun i j h _ hx =>
    hx.trans (ENNReal.ofReal_le_ofReal (add_le_add_left (Nat.cast_le.mpr h) 1))
  have hall : ⋃ n, K n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n,hn⟩ := exists_nat_gt (dist p y)
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    change edist p y ≤ ENNReal.ofReal ((n:ℝ)+1)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have he := tendsto_measure_iUnion_atTop (μ := (ν : Measure X)) hmono
  rw [hall,measure_univ] at he
  have ht : Tendsto (fun n => (ν : Measure X).real (K n)) atTop (𝓝 1) := by
    simpa only [Measure.real,ENNReal.toReal_one,comp_def] using
      (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp he
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))).exists
  exact ⟨(n:ℝ)+1,by positivity,hn⟩

/-- The compact-exhaustion consequence of the same smooth convergence on
the regular set used for local charts (Bamler III, Theorem 2.5 and §15.1).
The input is an entirely regular, intrinsic strict-interior slice; the domain and
the native kernel masses come from the given closed-limit presentation. -/
def ClosedFourDimensionalRegularSliceExhaustion (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u)
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 < h) (b : ℝ) (Q : MetricFlowPair.{u} (Iic h))
      (full : Q.times = Iic h), Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
    ∀ D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh.le b Q,
      let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
      let F := Q.flow.restrict ι
      ∀ (t : ℝ) (ht : t < h),
      let τ : Q.times := ⟨t,full.ge ht.le⟩
      ∀ (p : F.Slice ⟨t,ht⟩) (hintr : F.IsIntrinsicAt ⟨t,ht⟩)
        (hreg : ∀ x : F.Slice ⟨t,ht⟩, F.HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4),
      let R := goodSliceRealization F ordConnected_Iio
        (show (Iio h).Nontrivial from
          ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
        ht 4 p hreg hintr
      ∀ x : R.model.M, ∀ K : Set R.model.M, IsCompact K →
        ∃ c : RegularSliceComparison R.model.metric
        x (fun i => D.metric i t) (D.sliceKernel t)
        (fun C => (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).real (R.identify '' C)),
        K ⊆ c.domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The distinguished zero-time measures of this closed presentation are
probabilities at every index, since zero belongs to every closed row. -/
theorem ClosedNoncollapsedLimitPresentation.zero_kernel_probability
    {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q) (i : ℕ) :
    IsProbabilityMeasure (D.sliceKernel 0 i) := by
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (D.metric i) ordConnected_Icc
    (D.ricciFlow i).locallySmooth (c := 0)
  have h0 : 0 ∈ (closedPoleSlab (D.depth i) h hh).carrier :=
    ⟨by have := Nat.cast_nonneg (α := ℝ) (D.depth i); change -((D.depth i : ℝ)+1) ≤ 0; linarith,hh⟩
  have htop : h ∈ (closedPoleSlab (D.depth i) h hh).carrier := ⟨h0.1.trans hh,le_rfl⟩
  exact (hK h0 h htop hh).isProbabilityMeasure_conjugate le_rfl hh le_rfl (D.pole i)

/-- The positive kernel mass at the actual centers forces representation in
one fixed compact smooth chart. In the conclusion their representatives
converge to a genuine time-zero point of the canonical Riemannian realization. -/
theorem ClosedNoncollapsedLimitPresentation.captures_zero_center
    (hdim : Module.finrank ℝ E = 4) (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {h b : ℝ} (hh : 0 < h) {Q : MetricFlowPair.{u} (Iic h)} (full : Q.times = Iic h)
    (hcont : Q.flow.IsFutureContinuous) (hpole : Q.HasSingletonSlice h)
    (D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh.le b Q)
    (z : ℕ → N) {r L : ℝ} (hr : 0 < r)
    (hhalf : ∀ᶠ i in atTop, 1 / 2 ≤ (D.sliceKernel 0 i).real
      (riemannianClosedBallOf (D.metric i 0) (z i) r))
    (hscalar : Tendsto (fun i => metricScalarAt (D.metric i 0) (z i)) atTop (𝓝 L)) :
    let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
    let F := Q.flow.restrict ι
    let τ : Q.times := ⟨0,full.ge hh.le⟩
    ∀ (p : F.Slice ⟨0,hh⟩) (hintr : F.IsIntrinsicAt ⟨0,hh⟩)
      (hreg : ∀ x : F.Slice ⟨0,hh⟩, F.HasLocalDimension ⟨⟨0,hh⟩,x⟩ 4),
    let R := goodSliceRealization F ordConnected_Iio
      (show (Iio h).Nontrivial from
        ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
      hh 4 p hreg hintr
    ∃ (c : RegularSliceComparison R.model.metric R.model.basepoint
      (fun i => D.metric i 0) (D.sliceKernel 0)
      (fun C => (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).real (R.identify '' C))),
      c.RepresentsScalarCenter z L := by
  intro ι F τ p hintr hreg R
  let : ∀ i, IsProbabilityMeasure (D.sliceKernel 0 i) := D.zero_kernel_probability
  obtain ⟨A,hA,hmajor⟩ := exists_half_mass_edist_ball p (Q.conjugate.probability τ)
  have hcomp (s : ℝ) : IsCompact (riemannianClosedBallOf R.model.metric R.model.basepoint s) :=
    R.riemannianMetricComplete.closedEBall_isCompact _ _
  have heq : R.identify '' riemannianClosedBallOf R.model.metric R.model.basepoint A =
      {y | edist p y ≤ ENNReal.ofReal A} := by
    ext y
    obtain ⟨u,rfl⟩ := R.identify.surjective y
    rw [R.identify.injective.mem_set_image]
    change riemannianEDistOf R.model.metric R.model.basepoint u ≤ ENNReal.ofReal A ↔
      edist p (R.identify u) ≤ ENNReal.ofReal A
    rw [← R.edist_eq]
    have hbase : R.identify R.model.basepoint = p := R.identify.apply_symm_apply p
    rw [hbase]
  rw [← heq] at hmajor
  exact exists_center_of_exhausting_mass_comparison _ _ hcomp _ _ _
    ⟨A,hA,hmajor⟩ (hex hdim hh b Q full hcont hpole D 0 hh p hintr hreg R.model.basepoint)
    z hr hhalf hscalar

end RicciFlow.VolumeDichotomy
