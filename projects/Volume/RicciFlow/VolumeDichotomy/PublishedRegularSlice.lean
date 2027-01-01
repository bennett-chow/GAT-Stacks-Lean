/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentInteriorSupport
import RicciFlow.Bamler.Spacetime.RegularPartSpacetime

/-! Minimal published regular-slice existence for genuine noncollapsed closed
limits. Bamler III arXiv:2009.03243v2, RF-30-arxiv-2.tex,
Theorem2.4(b) (`Thm_XX_reg_determines_XX_intro`) gives full measure to the
regular slice, and Theorem2.5 (`Thm_R_RR_star_intro`) identifies its charts
with the n-dimensional smooth source comparisons. This is NOT a claim that
an exceptional-time slice is everywhere regular. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- One genuine four-dimensional regular chart exists at each strict-past
time of a genuine noncollapsed four-dimensional closed-source limit. This
precisely named published implication is an explicit parameter, not an axiom. -/
def ClosedLimitRegularSliceExistenceStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] [CompactSpace N] : Prop :=
  Module.finrank ℝ E = 4 → ∀ {h : ℝ} (hh : 0 ≤ h) (L : ℝ)
    (Q : MetricFlowPair.{u} (Iic h)),
    Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) →
    ∀ hfull : Q.times = Iic h, ∀ {b : ℝ} (_hb : b < h),
      ∃ φ : (closedLimitStrictPast Q hfull).RegularChart,
        φ.dim = 4 ∧ b ∈ φ.openTimes ∧ Nonempty φ.Carrier

/-- Concrete reference geometry at an arbitrary candidate time. The data
contain no mass, volume, reference-distance or tangent-regularity conclusion. -/
structure InteriorReferenceChart {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h) where
  chart : (closedLimitStrictPast Q hfull).RegularChart
  dimension : chart.dim = 4
  center : chart.Carrier
  left : ℝ
  right : ℝ
  later : ℝ
  left_lt : left < b
  right_gt : b < right
  later_gt : right < later
  window : Icc left later ⊆ chart.times
  future : Iio h
  future_gt : later < (future : ℝ)
  pole : (closedLimitStrictPast Q hfull).Slice future
  core : Set chart.Carrier
  core_compact : IsCompact core
  core_nhds : core ∈ 𝓝 center
  kernel_full_support :
    ((closedLimitStrictPast Q hfull).kernel ⟨b,hb⟩ future
      (show (⟨b,hb⟩ : Iio h) ≤ future from
        (right_gt.trans (later_gt.trans future_gt)).le) pole).support = univ

/-- Choose all actual reference data from just one genuine regular chart and
original pair full support. The future kernel pole is an actual slice point. -/
theorem exists_interiorReferenceChart
    {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (hfull : Q.times = Iic h) (hb : b < h)
    (hex : ∃ φ : (closedLimitStrictPast Q hfull).RegularChart,
      φ.dim = 4 ∧ b ∈ φ.openTimes ∧ Nonempty φ.Carrier) :
    Nonempty (InteriorReferenceChart Q hfull hb) := by
  classical
  obtain ⟨φ,hφdim,hφb,hφne⟩ := hex
  let q : φ.Carrier := Classical.choice hφne
  let T : Iio h := ⟨(b+h)/2,by change (b+h)/2 < h; linarith⟩
  have hbT : b < (T : ℝ) := by dsimp [T]; linarith
  let p : (closedLimitStrictPast Q hfull).Slice T :=
    Classical.choice (Q.conjugate.probability
      ⟨T,by rw [hfull]; exact (show (T : ℝ) < h from T.property).le⟩).nonempty
  have ho : φ.openTimes ∈ 𝓝 b := by
    simpa only [nhdsWithin_eq_nhds.2 (isOpen_Iio.mem_nhds (show b ∈ Iio h from hb))] using
      φ.openTimes_mem_nhdsWithin b hφb
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ho (isOpen_Iio.mem_nhds (show b ∈ Iio (T : ℝ) from hbT)))
  let c := b-ε/2
  let d := b+ε/4
  let r := b+ε/2
  have hsub : Icc c r ⊆ Metric.ball b ε := by
    intro t ht
    rw [Metric.mem_ball,Real.dist_eq]
    apply abs_lt.mpr
    dsimp [c,r] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hr : r < (T : ℝ) := (hball (hsub ⟨by dsimp [c,r]; linarith,le_rfl⟩)).2
  have : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  obtain ⟨K,hK,hKq⟩ := exists_compact_mem_nhds q
  have hsupp : ((closedLimitStrictPast Q hfull).kernel ⟨b,hb⟩ T hbT.le p).support = univ := by
    let B : Q.times := ⟨b,by rw [hfull]; exact hb.le⟩
    let U : Q.times := ⟨T,by rw [hfull]; exact (show (T : ℝ) < h from T.property).le⟩
    have hBU : B < U := hbT
    change (Q.flow.kernel B U hBU.le p).support = univ
    exact (Q.flow.sliceSupport_eq_kernel_support B U hBU p).symm.trans
      (Q.sliceSupport_eq_univ B)
  exact ⟨{
    chart := φ
    dimension := hφdim
    center := q
    left := c
    right := d
    later := r
    left_lt := by dsimp [c]; linarith
    right_gt := by dsimp [d]; linarith
    later_gt := by dsimp [d,r]; linarith
    window := fun _ ht => (hball (hsub ht)).1.1
    future := T
    future_gt := hr
    pole := p
    core := K
    core_compact := hK
    core_nhds := hKq
    kernel_full_support := hsupp }⟩

end RicciFlow.VolumeDichotomy
