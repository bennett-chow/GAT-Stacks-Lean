/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Figure111Transfer
import RoundLimitVolume
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-! # Total volume along Hamilton's selected sequence of curvature records

On a compact limit, one comparison ball contains the entire manifold. Its
order-zero convergence bounds the metrics in all tangent directions. Once the
comparison maps are onto, both bounds apply to the full Riemannian volumes.
-/

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedFlowSeq.{u, v, w} I} {a : ℝ} {ha : 0 < a}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- At any fixed time of the closed convergence window, each factor greater than
one eventually compares both metric quadratic forms on the entire compact limit.
The maps are precisely the maps of the selected sequence. -/
theorem TerminalTimeLimit.eventually_global_quadratic_bounds (L : TerminalTimeLimit X a ha)
    (hcompact : CompactSpace L.limit.M) {t : ℝ} (ht : t ∈ Icc (-a) 0)
    {q : ℝ} (hq : 1 < q) :
    ∀ᶠ i in atTop, ∀ (x : L.limit.M) (v : TangentSpace I x),
      let f := L.comparisonMaps.map i
      let g := (X.term (L.subseq (L.pullbacks.subseq i))).S.base.metric t
      g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v) ≤ q * (L.metric t).inner x v v ∧
      (L.metric t).inner x v v ≤ q * g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v) := by
  let : CompactSpace L.limit.M := hcompact
  obtain ⟨k, hk⟩ := L.compact_subset_patch univ isCompact_univ
  have hfull : (L.pullbacks.patch k : Set L.limit.M) = univ := eq_univ_of_univ_subset hk
  let : CompactSpace (L.pullbacks.patch k) :=
    isCompact_iff_compactSpace.mp (hfull ▸ isCompact_univ)
  have hconv : MetricCPConvergenceOn univ 0 (fun i => (L.pullbacks.pullback k i).base.metric t)
      ((L.metric t).restrictOpen (L.pullbacks.patch k))
      (L.limit.metric.restrictOpen (L.pullbacks.patch k)) := by
    intro ε hε
    obtain ⟨j, hj⟩ := L.pullbacks.convergence k univ isCompact_univ 0 ε hε
    exact ⟨j, fun i hi => hj i hi t ht⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  let ε := min (q - 1) (1 - 1 / q)
  have hε : 0 < ε := lt_min (sub_pos.mpr hq)
    (sub_pos.mpr ((div_lt_one hq0).mpr hq))
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hconv.eventually_quadratic_bounds isCompact_univ hε)
  refine eventually_atTop.mpr ⟨j + L.pullbacks.offset k, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = i + L.pullbacks.offset k :=
    ⟨n - L.pullbacks.offset k, by omega⟩
  have hi : j ≤ i := by omega
  intro x v
  let z : L.pullbacks.patch k := ⟨x, hk (mem_univ x)⟩
  have h := hj i hi z (mem_univ z) v
  erw [L.pullbacks.inner_eq k i t z v v, SmoothRiemannianMetric.restrictOpen_inner,
    DifferentialGeometry.mfderiv_restrict_open] at h
  let V := (L.metric t).inner x v v
  have hV : 0 ≤ V := metric_inner_self_nonneg (L.metric t) x v
  have hhi : 1 + ε ≤ q := by linarith [min_le_left (q - 1) (1 - 1 / q)]
  have hlo : 1 / q ≤ 1 - ε := by linarith [min_le_right (q - 1) (1 - 1 / q)]
  constructor
  · exact h.2.trans (mul_le_mul_of_nonneg_right hhi hV)
  · rw [mul_comm q]
    apply (div_le_iff₀ hq0).mp
    exact (show V / q ≤ (1 - ε) * V by
      rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right hlo hV).trans h.1
-- End of eventually_global_quadratic_bounds

private theorem tendsto_real_of_eventual_volume_bounds {v : ℕ → ℝ} {V : ℝ} (d : ℕ)
    (hb : ∀ q : ℝ, 1 < q → ∀ᶠ i in atTop,
      v i ≤ Real.sqrt (q ^ d) * V ∧ V ≤ Real.sqrt (q ^ d) * v i) :
    Tendsto v atTop (𝓝 V) := by
  have hscale (b : ℝ) : Tendsto (fun q : ℝ => Real.sqrt (q ^ d) * b) (𝓝[>] 1) (𝓝 b) := by
    have hc : Continuous (fun q : ℝ => Real.sqrt (q ^ d) * b) := by fun_prop
    simpa only [one_pow, Real.sqrt_one, one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  apply tendsto_order.mpr
  constructor
  · intro b hbV
    obtain ⟨q, hqsmall, (hq : 1 < q)⟩ :=
      (((hscale b).eventually_lt_const hbV).and self_mem_nhdsWithin).exists
    filter_upwards [hb q hq] with i hi
    exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (pow_pos (zero_lt_one.trans hq) _))).mp
      (hqsmall.trans_le hi.2)
  · intro b hVb
    obtain ⟨q, hqsmall, (hq : 1 < q)⟩ :=
      (((hscale V).eventually_lt_const hVb).and self_mem_nhdsWithin).exists
    filter_upwards [hb q hq] with i hi
    exact hi.1.trans_lt hqsmall

private local instance {D : RealTimeInterval} (F : PointedFlowData.{u, v, w} I D) :
    MeasurableSpace F.M := borel F.M
private local instance {D : RealTimeInterval} (F : PointedFlowData.{u, v, w} I D) :
    BorelSpace F.M := ⟨rfl⟩
private local instance (P : PointedRiemannianManifold.{u, v, w} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, v, w} I) :
    BorelSpace P.M := ⟨rfl⟩

/-- The volumes of the actual selected sequence converge on every fixed slice
of a compact terminal limit with connected sequence members. -/
theorem TerminalTimeLimit.tendsto_total_volume [I.Boundaryless] (L : TerminalTimeLimit X a ha)
    (hcompact : CompactSpace L.limit.M) (hconnected : ∀ j, ConnectedSpace (X.term j).M)
    {t : ℝ} (ht : t ∈ Icc (-a) 0) :
    Tendsto (fun i =>
      let F := X.term (L.subseq (L.pullbacks.subseq i))
      (riemannianVolumeMeasure I F.M (F.S.base.metric t)).real univ)
      atTop (𝓝 ((riemannianVolumeMeasure I L.limit.M (L.metric t)).real univ)) := by
  let : CompactSpace L.limit.M := hcompact
  obtain ⟨i₀, hglobal⟩ := L.eventually_global_comparison hcompact hconnected
  apply tendsto_real_of_eventual_volume_bounds (Module.finrank ℝ E)
  intro q hq
  filter_upwards [eventually_ge_atTop i₀, L.eventually_global_quadratic_bounds hcompact ht hq]
    with i hi hbounds
  obtain ⟨_, _, Φ, hmap, _⟩ := hglobal i hi
  let F := X.term (L.subseq (L.pullbacks.subseq i))
  let g := Diffeomorph.pullbackMetric (F.S.base.metric t) Φ
  have hb (x : L.limit.M) (v : TangentSpace I x) :
      g.inner x v v ≤ q * (L.metric t).inner x v v ∧
      (L.metric t).inner x v v ≤ q * g.inner x v v := by
    rw [show g.inner x v v = (F.S.base.metric t).inner (Φ x)
        (mfderiv I I Φ x v) (mfderiv I I Φ x v) from Diffeomorph.pullbackMetric_inner _ _ _ _ _]
    have hf : (Φ : L.limit.M → F.M) = L.comparisonMaps.map i := funext hmap
    rw [hf]
    exact hbounds x v
  have hV : (riemannianVolumeMeasure I L.limit.M g).real univ =
      (riemannianVolumeMeasure I F.M (F.S.base.metric t)).real univ := by
    simp only [g, Measure.real, riemannianVolumeMeasure_pullback,
      Measure.map_apply Φ.symm.continuous.measurable MeasurableSet.univ, preimage_univ]
  change (riemannianVolumeMeasure I F.M (F.S.base.metric t)).real univ ≤ _ ∧ _ ≤
    _ * (riemannianVolumeMeasure I F.M (F.S.base.metric t)).real univ
  rw [← hV]
  have hq0 := zero_lt_one.trans hq
  exact ⟨_root_.RicciFlow.RoundLimitVolume.volume_le_of_metric_bound _ _ hq0
      (fun x v => (hb x v).1) univ,
    _root_.RicciFlow.RoundLimitVolume.volume_le_of_metric_bound _ _ hq0
      (fun x v => (hb x v).2) univ⟩
-- End of tendsto_total_volume

namespace HamiltonPositiveRicci

variable [CompleteSpace E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q) (A : ℝ) (hA : 0 < A)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hM hpos in
/-- At any fixed time in the closed convergence window, the parabolically
rescaled volumes of Hamilton’s selected records tend to the volume of that limit slice. -/
theorem recordLimit_tendsto_rescaled_slice_volume
    (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha)
    {s : ℝ} (hs : s ∈ Icc (-a) 0) :
    Tendsto (fun i =>
      let j := N + L.subseq (L.pullbacks.subseq i)
      Real.sqrt (hamiltonBlowupScale P Q j) ^ 3 *
        (riemannianVolumeMeasure I M
          (P.S.base.metric (Q.time j + s / hamiltonBlowupScale P Q j))).real univ)
      atTop (𝓝 ((riemannianVolumeMeasure I L.limit.M (L.metric s)).real univ)) := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  have hc := recordLimit_compactSpace hT hM hpos P hD Q hsel A hA N hN L
  have h := L.tendsto_total_volume hc (fun _ => hM.2.1) hs
  apply h.congr
  intro i
  let j := N + L.subseq (L.pullbacks.subseq i)
  change (riemannianVolumeMeasure I M
      ((hamiltonRescaledSolution P Q hsel j).base.metric s)).real univ =
    Real.sqrt (hamiltonBlowupScale P Q j) ^ 3 * _
  rw [hamiltonRescaledSolution, parabolicSolution_metric]
  exact _root_.RicciFlow.RoundLimitVolume.real_volume_scale_three hM.2.2.2 _ _ _
-- End of recordLimit_tendsto_rescaled_slice_volume

include hM hpos in
/-- At the actual Hamilton record indices selected by the terminal limit, the
original volume multiplied by the three-halves power of the scalar record tends
to the total volume of the terminal metric. -/
theorem recordLimit_tendsto_rescaled_total_volume
    (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha) :
    Tendsto (fun i =>
      let j := N + L.subseq (L.pullbacks.subseq i)
      Real.sqrt (hamiltonBlowupScale P Q j) ^ 3 *
        (riemannianVolumeMeasure I M (P.S.base.metric (Q.time j))).real univ)
      atTop (𝓝 ((riemannianVolumeMeasure I L.limit.M (L.metric 0)).real univ)) := by
  simpa only [zero_div, add_zero] using
    recordLimit_tendsto_rescaled_slice_volume hT hM hpos P hD Q hsel A hA N hN L
      (s := 0) ⟨neg_nonpos.mpr ha.le, le_rfl⟩
-- End of recordLimit_tendsto_rescaled_total_volume

end HamiltonPositiveRicci

end DifferentialGeometry.PDE.RicciFlow
