/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RecordVolumeDegree
import BackwardRecordLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Volumes at fixed backward times of Hamilton's scalar records

At rescaled time s the covering sphere has radius √(6 − 4s). The same
subsequence principle gives this volume along every marked scalar record.
-/

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set Filter MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology NNReal

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (L : PointedRiemannianManifold.{u, v, w} I) :
    MeasurableSpace L.M := borel L.M
private local instance (L : PointedRiemannianManifold.{u, v, w} I) : BorelSpace L.M := ⟨rfl⟩

include hM hpos in
/-- At a fixed time of the closed backward window, the volume of the limit is
that of the radius-√(6−4s) sphere divided by the original fundamental group order. -/
theorem recordLimit_slice_volume_eq_fundamentalGroup_order
    (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha)
    (p : M) {s : ℝ} (hs : s ∈ Icc (-a) 0) :
    (riemannianVolumeMeasure I L.limit.M (L.metric s)).real univ =
      2 * Real.pi ^ 2 * Real.sqrt (6 - 4 * s) ^ 3 / Nat.card (FundamentalGroup M p) := by
  let : CompactSpace L.limit.M := recordLimit_compactSpace hT hM hpos P hD Q hsel A hA N hN L
  obtain ⟨hp, hmetric, _, _⟩ :=
    recordLimit_backward_shrinking_metric hT hM hpos P hD Q hsel A hA N hN L s hs
  rw [hmetric, _root_.RicciFlow.RoundLimitVolume.real_volume_scale_three hM.2.2.2,
    recordLimit_total_volume_eq_fundamentalGroup_order hT hM hpos P hD Q hsel A hA N hN L p]
  have hradius : Real.sqrt (6 - 4 * s) = Real.sqrt (1 - 2 * s / 3) * Real.sqrt 6 := by
    rw [← Real.sqrt_mul hp.le]
    congr 1
    ring
  rw [hradius, mul_pow, pow_succ (Real.sqrt 6) 2, Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]
  ring
-- End of recordLimit_slice_volume_eq_fundamentalGroup_order

include hT hM hpos hD hsel in
/-- At every fixed nonpositive rescaled time, the total-volume profile holds
along the entire sequence of scalar records. -/
theorem hamilton_records_tendsto_backward_volume_profile (p : M) {s : ℝ} (hs : s ≤ 0) :
    Tendsto (fun j => Real.sqrt (hamiltonBlowupScale P Q j) ^ 3 *
      (riemannianVolumeMeasure I M
        (P.S.base.metric (Q.time j + s / hamiltonBlowupScale P Q j))).real univ)
      atTop (𝓝 (2 * Real.pi ^ 2 * Real.sqrt (6 - 4 * s) ^ 3 /
        Nat.card (FundamentalGroup M p))) := by
  let a := 1 - s
  have ha : 0 < a := by dsimp only [a]; linarith
  have hwindow : s ∈ Icc (-a) 0 := ⟨by dsimp only [a]; linarith, hs⟩
  have hA : 0 < a + 1 := by positivity
  apply Filter.tendsto_of_subseq_tendsto
  intro f hf
  let Qf := Q.reindex f
  have hrecord := hamiltonBlowupPointSelection_reindex P Q hsel hf
  obtain ⟨N, hN, hlimits⟩ := recordFlowSeq_compactness hT hM hpos P hD Qf hrecord (a + 1) hA
  obtain ⟨L⟩ := hlimits a ha (by linarith)
  have h := recordLimit_tendsto_rescaled_slice_volume hT hM hpos P hD Qf hrecord
    (a + 1) hA N hN L hwindow
  rw [recordLimit_slice_volume_eq_fundamentalGroup_order hT hM hpos P hD Qf hrecord
    (a + 1) hA N hN L p hwindow] at h
  exact ⟨fun i => N + L.subseq (L.pullbacks.subseq i), h⟩
-- End of hamilton_records_tendsto_backward_volume_profile

private theorem tendstoUniformlyOn_Icc_of_antitone
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (hpoint : ∀ t ∈ Icc a b, Tendsto (fun i => F i t) atTop (𝓝 (f t)))
    (hanti : ∀ᶠ i in atTop, AntitoneOn (F i) (Icc a b)) :
    TendstoUniformlyOn F f atTop (Icc a b) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  intro U hU x hx
  obtain ⟨ε, hε, hclose⟩ := Metric.mem_uniformity_dist.mp hU
  have he : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 4) he
  let l := max a (x - δ / 2)
  let r := min b (x + δ / 2)
  have hlx : l ≤ x := max_le hx.1 (by linarith)
  have hxr : x ≤ r := le_min hx.2 (by linarith)
  have hl : l ∈ Icc a b := ⟨le_max_left _ _, hlx.trans hx.2⟩
  have hr : r ∈ Icc a b := ⟨hx.1.trans hxr, min_le_left _ _⟩
  have hld : dist l x < δ := by
    rw [Real.dist_eq, abs_lt]
    have hl₀ : x - δ / 2 ≤ l := le_max_right _ _
    constructor <;> linarith
  have hrd : dist r x < δ := by
    rw [Real.dist_eq, abs_lt]
    have hr₀ : r ≤ x + δ / 2 := min_le_right _ _
    constructor <;> linarith
  have hfl := hcont hld
  have hfr := hcont hrd
  refine ⟨Icc a b ∩ Metric.ball x (δ / 2), inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity))), ?_⟩
  filter_upwards [hanti, Metric.tendsto_nhds.mp (hpoint l hl) (ε / 4) he,
    Metric.tendsto_nhds.mp (hpoint r hr) (ε / 4) he] with i hmono hil hir y hy
  have hyd : dist y x < δ / 2 := hy.2
  have hfy := hcont (hyd.trans (by linarith : δ / 2 < δ))
  rw [Real.dist_eq, abs_lt] at hyd
  have hly : l ≤ y := max_le hy.1.1 (by linarith [hyd.1])
  have hyr : y ≤ r := le_min hy.1.2 (by linarith [hyd.2])
  have hleft := hmono hl hy.1 hly
  have hright := hmono hy.1 hr hyr
  apply hclose
  rw [Real.dist_eq, abs_lt] at hfl hfr hil hir hfy ⊢
  constructor <;> linarith [hfl.1, hfl.2, hfr.1, hfr.2, hil.1, hil.2,
    hir.1, hir.2, hfy.1, hfy.2]

include hT hM hpos hD in
/-- Nonnegative Ricci curvature makes squared lengths decrease. The determinant
comparison on the closed three-manifold gives the same order for total volumes. -/
theorem hamilton_volume_antitoneOn :
    AntitoneOn (fun t => (riemannianVolumeMeasure I M (P.S.base.metric t)).real univ)
      (Ico 0 T) := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  have hRic := hamilton_ricci_nonnegative hT hM hpos P hD
  intro u hu v hv huv
  have hcar : Icc 0 v ⊆ P.D.carrier := by
    rw [hD]
    exact fun t ht => ⟨ht.1, ht.2.trans_lt hv.2⟩
  have hreg : Ioo 0 v ⊆ P.D.regular := by
    rw [hD]
    exact fun t ht => ⟨ht.1, ht.2.trans hv.2⟩
  have hb (x : M) (w : TangentSpace I x) :
      (P.S.base.metric v).inner x w w ≤ 1 * (P.S.base.metric u).inner x w w := by
    rw [one_mul]
    apply Perelman.CanonicalNeighborhood.metric_inner_antitoneOn_of_ricci_nonnegative_interior
      P.S P.isSmooth.isSolution hcar hreg _ x w ⟨hu.1, huv⟩ ⟨hv.1, le_rfl⟩ huv
    intro t ht y z
    exact hRic v hv.1 hv.2 t ⟨ht.1.le, ht.2.le⟩ y z
  simpa using _root_.RicciFlow.RoundLimitVolume.volume_le_of_metric_bound
    (P.S.base.metric u) (P.S.base.metric v) zero_lt_one hb univ
-- End of hamilton_volume_antitoneOn

include hT hM hpos hD hsel in
/-- On each fixed compact backward interval the rescaled-volume profile converges
uniformly in time along the entire sequence of scalar records. -/
theorem hamilton_records_tendstoUniformlyOn_backward_volume_profile (p : M) (A : ℝ≥0) :
    TendstoUniformlyOn
      (fun j s => Real.sqrt (hamiltonBlowupScale P Q j) ^ 3 *
        (riemannianVolumeMeasure I M
          (P.S.base.metric (Q.time j + s / hamiltonBlowupScale P Q j))).real univ)
      (fun s => 2 * Real.pi ^ 2 * Real.sqrt (6 - 4 * s) ^ 3 /
        Nat.card (FundamentalGroup M p)) atTop (Icc (-(A : ℝ)) 0) := by
  apply tendstoUniformlyOn_Icc_of_antitone (by fun_prop)
    (fun s hs => hamilton_records_tendsto_backward_volume_profile hT hM hpos P hD Q hsel p hs.2)
  obtain ⟨N, hN⟩ := hsel.2.2.2.1 A
  filter_upwards [eventually_ge_atTop N] with j hj
  have hQ := hsel.1 j
  have hmark := hsel.2.2.1 j
  rw [hD] at hmark
  have htime {s : ℝ} (hs : s ∈ Icc (-(A : ℝ)) 0) :
      Q.time j + s / hamiltonBlowupScale P Q j ∈ Ico 0 T := by
    have hlo : -(Q.time j) ≤ s / hamiltonBlowupScale P Q j :=
      (le_div_iff₀ hQ).mpr (by nlinarith [hN j hj, hs.1])
    have hhi := div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le
    exact ⟨by linarith, by linarith [hmark.2]⟩
  intro u hu v hv huv
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hamilton_volume_antitoneOn hT hM hpos P hD (htime hu) (htime hv)
  linarith [div_le_div_of_nonneg_right huv hQ.le]
-- End of hamilton_records_tendstoUniformlyOn_backward_volume_profile

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
