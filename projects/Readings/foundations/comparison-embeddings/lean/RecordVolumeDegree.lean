/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RecordLimitVolume
import RoundSphericalQuotientVolume

/-! # The order of the fundamental group from Hamilton's scalar records

Every smooth terminal limit gives the same numerical volume on the original
manifold. Every subsequence of records has such a further limit.
-/

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Set Filter MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology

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

/-- Reindex a sequence of Hamilton's marked points and times together. -/
def HamiltonBlowup.reindex {S : Type*} (Q : HamiltonBlowup S) (f : ℕ → ℕ) : HamiltonBlowup S :=
  ⟨Q.point ∘ f, Q.time ∘ f⟩

include hsel in
omit [SigmaCompactSpace M] in
/-- All the scalar record conditions survive an index map tending to infinity.
In particular every subsequence admits the same compactness argument. -/
theorem hamiltonBlowupPointSelection_reindex {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    hamiltonBlowupPointSelection P (Q.reindex f) := by
  refine ⟨fun i => hsel.1 (f i), fun i => hsel.2.1 (f i), fun i => hsel.2.2.1 (f i), ?_,
    fun i => hsel.2.2.2.2.1 (f i), fun i => hsel.2.2.2.2.2 (f i)⟩
  intro b
  obtain ⟨N, hN⟩ := hsel.2.2.2.1 b
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hf.eventually (eventually_ge_atTop N))
  exact ⟨n, fun i hi => hN (f i) (hn i hi)⟩
-- End of hamiltonBlowupPointSelection_reindex

private theorem round_sixth_volume_constant (d : ℝ) :
    2 * Real.pi ^ 2 / ((Real.sqrt (1 / 6)) ^ 3 * d) =
      12 * Real.sqrt 6 * Real.pi ^ 2 / d := by
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_pow, one_pow, div_mul_eq_div_div,
    div_div_eq_mul_div, div_one]
  congr 1
  rw [pow_succ (Real.sqrt 6) 2, Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]
  ring

include hM hpos in
/-- The actual terminal metric has curvature one sixth. Via one late comparison
diffeomorphism its total volume is determined by the original fundamental group. -/
theorem recordLimit_total_volume_eq_fundamentalGroup_order
    (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha)
    (p : M) :
    (riemannianVolumeMeasure I L.limit.M (L.metric 0)).real univ =
      12 * Real.sqrt 6 * Real.pi ^ 2 / Nat.card (FundamentalGroup M p) := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  obtain ⟨_, Φ, _, _, _, _, hsec⟩ :=
    recordLimit_transfer_round_metric hT hM hpos P hD Q hsel A hA N hN L
  have h := Geometry.real_volume_of_constant_positive_sectional_curvature hM.2.2.2
    (Diffeomorph.pullbackMetricCross (L.metric 0) Φ.symm) p (by norm_num : 0 < (1 / 6 : ℝ)) hsec
  rw [riemannianVolumeMeasure_pullback_cross, Measure.real_def, Measure.map_apply
    Φ.symm.symm.continuous.measurable MeasurableSet.univ, preimage_univ] at h
  exact h.trans (round_sixth_volume_constant _)
-- End of recordLimit_total_volume_eq_fundamentalGroup_order

include hM hpos in
/-- Along the subsequence defining any actual record limit, the rescaled
volumes converge to the numerical spherical volume for the original manifold. -/
theorem recordLimit_tendsto_volume_of_fundamentalGroup_order
    (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
    {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha)
    (p : M) :
    Tendsto (fun i =>
      let j := N + L.subseq (L.pullbacks.subseq i)
      Real.sqrt (hamiltonBlowupScale P Q j) ^ 3 *
        (riemannianVolumeMeasure I M (P.S.base.metric (Q.time j))).real univ)
      atTop (𝓝 (12 * Real.sqrt 6 * Real.pi ^ 2 / Nat.card (FundamentalGroup M p))) := by
  rw [← recordLimit_total_volume_eq_fundamentalGroup_order hT hM hpos P hD Q hsel A hA N hN L p]
  exact recordLimit_tendsto_rescaled_total_volume hT hM hpos P hD Q hsel A hA N hN L
-- End of recordLimit_tendsto_volume_of_fundamentalGroup_order

include hT hM hpos hD hsel in
/-- The numerical rescaled-volume limit holds along the entire sequence of
Hamilton's scalar records. The chosen basepoint for the fundamental group is arbitrary. -/
theorem hamilton_records_tendsto_volume_of_fundamentalGroup_order (p : M) :
    Tendsto (fun j => Real.sqrt (hamiltonBlowupScale P Q j) ^ 3 *
      (riemannianVolumeMeasure I M (P.S.base.metric (Q.time j))).real univ)
      atTop (𝓝 (12 * Real.sqrt 6 * Real.pi ^ 2 / Nat.card (FundamentalGroup M p))) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro f hf
  let Qf := Q.reindex f
  have hrecord := hamiltonBlowupPointSelection_reindex P Q hsel hf
  obtain ⟨N, hN, hlimits⟩ :=
    recordFlowSeq_compactness hT hM hpos P hD Qf hrecord 1 zero_lt_one
  obtain ⟨L⟩ := hlimits (1 / 2) (by norm_num) (by norm_num)
  refine ⟨fun i => N + L.subseq (L.pullbacks.subseq i), ?_⟩
  exact recordLimit_tendsto_volume_of_fundamentalGroup_order hT hM hpos P hD Qf hrecord
    1 zero_lt_one N hN L p
-- End of hamilton_records_tendsto_volume_of_fundamentalGroup_order

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
