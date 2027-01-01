/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Figure111Transfer
import EinsteinSlabs

/-! # The whole backward metric of Hamilton's scalar-record limit

All original points in the pre-record interval satisfy the same pinching bound.
This identifies the metric on every slice of the actual pointed limit.
-/

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Bundle Filter Set DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)

include hM hpos hD in
/-- The error in the Einstein equation is uniformly small at every point and
every time on the original record's entire backward interval. -/
theorem uniform_defect_on_backward_records :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ i s,
      s ∈ Icc (-(hamiltonBlowupScale P Q i * Q.time i)) 0 → ∀ x : M,
      let S := hamiltonRescaledSolution P Q hsel i
      traceFreeRicciNormSq S.scalar (ricciNorm S) s x ≤ C * hamiltonBlowupScale P Q i ^ (-δ) := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨δ, C, hδ, hδ₁, hC, hratio⟩ :=
    hamilton_pinching_implies_pinch_estimate hT hM g₀ hpos P hD
  refine ⟨δ, C, hδ, hδ₁, hC, ?_⟩
  intro i s hs x
  let k := hamiltonBlowupScale P Q i
  let t := parabolicTime (Q.time i) k s
  have hk : 0 < k := hsel.1 i
  have ht : t ∈ P.D.carrier := by
    have hti := hsel.2.2.1 i
    rw [hD] at hti ⊢
    have htT : Q.time i < T := hti.2
    have hlow : -(Q.time i) ≤ s / k := (le_div_iff₀ hk).mpr (by nlinarith [hs.1])
    have hhigh : s / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hk.le
    change 0 ≤ Q.time i + s / k ∧ Q.time i + s / k < T
    constructor <;> linarith
  let r := P.S.scalar t x
  have hr : 0 < r := hamilton_scalar_positive hT hM g₀ hpos P hD t ht x
  have hrk : r ≤ k := by
    have hmax := hsel.2.2.2.2.2 i s x hs.1 hs.2
    change k⁻¹ * r ≤ 1 at hmax
    rw [mul_comm, ← div_eq_mul_inv] at hmax
    exact (div_le_one hk).mp hmax
  let d := traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) t x
  have hd : d ≤ C * r ^ (2 - δ) := by
    have h := (div_le_iff₀ (sq_pos_of_pos hr)).mp (hratio t ht x)
    change d ≤ (C * r ^ (-δ)) * r ^ 2 at h
    rwa [mul_assoc, ← Real.rpow_two r, ← Real.rpow_add hr, show -δ + 2 = 2 - δ by ring] at h
  have hp := Real.rpow_le_rpow hr.le hrk (show 0 ≤ 2 - δ by linarith)
  dsimp only
  rw [hamilton_rescaled_tracefree_ricci_norm_sq_identity P Q hsel i s x]
  change k⁻¹ ^ 2 * d ≤ C * k ^ (-δ)
  calc
    _ ≤ k⁻¹ ^ 2 * (C * k ^ (2 - δ)) :=
      mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hp hC)) (sq_nonneg _)
    _ = C * k ^ (-δ) := by
      rw [← Real.rpow_two k⁻¹, Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
      calc
        k ^ (-(2 : ℝ)) * (C * k ^ (2 - δ)) = C * (k ^ (-(2 : ℝ)) * k ^ (2 - δ)) := by ring
        _ = C * k ^ (-δ) := by rw [← Real.rpow_add hk]; ring_nf
-- End of uniform_defect_on_backward_records

variable (A : ℝ) (hA : 0 < A) (N : ℕ)
  (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)
  {a : ℝ} {ha : 0 < a} (L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha)

include hM hpos in
/-- The trace-free Ricci tensor vanishes at every point of every slice of the
closed backward limit, including both endpoints. -/
theorem recordLimit_einstein_on_backward_interval (s : ℝ) (hs : s ∈ Icc (-a) 0)
    (x : L.limit.M) :
    metricRicci (L.metric s) x - (metricScalarAt (L.metric s) x / 3) •
      metricTensor0S (L.metric s) x = 0 := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  obtain ⟨k, hx⟩ := L.pullbacks.cover x
  let z : L.pullbacks.patch k := ⟨x, hx⟩
  let j := fun i => N + L.patchIndex k i
  let y : ℕ → M := fun i => (L.patchMap k i z : M)
  let defect := fun i =>
    let S := hamiltonRescaledSolution P Q hsel (j i)
    traceFreeRicciNormSq S.scalar (ricciNorm S) s (y i)
  have hconv : Tendsto defect atTop
      (𝓝 (normSq0S (I := I) (L.metric s) x 2 (metricRicci (L.metric s) x) -
        metricScalarAt (L.metric s) x ^ 2 / 3)) :=
    (L.tendsto_source_ricciNormSq k z hs).sub (((L.tendsto_source_scalar k z hs).pow 2).div_const 3)
  have hj : StrictMono j := fun _ _ hij => Nat.add_lt_add_left (L.patchIndex_strictMono k hij) N
  obtain ⟨δ, C, hδ, _, _, hbound⟩ := uniform_defect_on_backward_records hT hM hpos P hD Q hsel
  have hscale := (hamilton_blowup_scale_tendsto_at_top hT P hD Q hsel).comp hj.tendsto_atTop
  have hupper : Tendsto (fun i => C * hamiltonBlowupScale P Q (j i) ^ (-δ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun i => hamiltonBlowupScale P Q (j i) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ).comp hscale
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hpow
  obtain ⟨J, hJ⟩ := hsel.2.2.2.1 (-s)
  have hdecay : Tendsto defect atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Eventually.of_forall fun i =>
        trace_free_ricci_norm_sq_nonneg (hamiltonRescaledSolution P Q hsel (j i))
          (fun _ _ => hM.2.2.2) s (y i)
    · filter_upwards [hj.tendsto_atTop.eventually_ge_atTop J] with i hi
      exact hbound (j i) s ⟨by linarith [hJ (j i) hi], hs.2⟩ (y i)
  exact traceFreeRicci_eq_zero_of_defect_eq_zero hM.2.2.2 (L.metric s) x
    (tendsto_nhds_unique hconv hdecay)
-- End of recordLimit_einstein_on_backward_interval

include hM hpos in
/-- Every backward slice of every pointed limit of the scalar records is the
specified multiple of the terminal metric. Its scalar and sectional curvature
are determined on the whole manifold by the same marked normalization. -/
theorem recordLimit_backward_shrinking_metric (s : ℝ) (hs : s ∈ Icc (-a) 0) :
    ∃ hp : 0 < 1 - 2 * s / 3,
      L.metric s = scaleMetric (1 - 2 * s / 3) hp (L.metric 0) ∧
      (∀ x : L.limit.M, metricScalarAt (L.metric s) x = 3 / (3 - 2 * s)) ∧
      ∀ (x : L.limit.M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Geometry.Riemannian.sectionalCurvature (L.metric s) x v w = 1 / (6 - 4 * s) := by
  let : I.Boundaryless := hM.2.2.1
  let : ConnectedSpace L.limit.M := L.connected
  let p := L.limit.basepoint
  have hd : Module.finrank ℝ (TangentSpace I p) = 3 := hM.2.2.2
  let : Nontrivial (TangentSpace I p) := Module.nontrivial_of_finrank_eq_succ hd
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I p)
  have hEin := recordLimit_einstein_on_backward_interval hT hM hpos P hD Q hsel A hA N hN L
  let D := RealTimeInterval.closed (-a) 0 (neg_nonpos.mpr ha.le)
  let S : SolutionOn (I := I) (M := L.limit.M) D := { base.metric := L.metric }
  let k := fun t => metricScalarAt (L.metric t) p / 3
  have hcoef (t : ℝ) (ht : t ∈ Icc (-a) 0) (x : L.limit.M) (v w : TangentSpace I x) :
      S.ricciAt t x (vec2 v w) = k t * (L.metric t).inner x v w := by
    obtain ⟨r, hr⟩ := metricScalar_const_of_dScalar_zero (L.metric t)
      (differential_metricScalar_eq_zero_of_traceFreeRicci_eq_zero
        hM.2.2.2 (L.metric t) (hEin t ht))
    change metricRicciAt (L.metric t) x (vec2 v w) =
      (metricScalarAt (L.metric t) p / 3) * (L.metric t).inner x v w
    rw [← metricRicci_apply, sub_eq_zero.mp (hEin t ht x), Tensor0SSpace.smul_apply,
      metricTensor0S_apply, hr x, hr p]
    rfl
  have hterminal := recordLimit_scalar_and_sectional hT hM hpos P hD Q hsel A hA N hN L
  obtain ⟨hpositive, hmetric⟩ := _root_.RicciFlow.EinsteinSlabs.metric_of_einstein_slices S
    L.solution (neg_nonpos.mpr ha.le) (fun _ h => h) (fun _ h => h) p u hu k hcoef s hs
  have hfactor : 1 - 2 * k 0 * (s - 0) = 1 - 2 * s / 3 := by
    dsimp only [k]
    rw [hterminal.1 p]
    ring
  rw [hfactor] at hpositive
  have heq : L.metric s = scaleMetric (1 - 2 * s / 3) hpositive (L.metric 0) := by
    simpa only [hfactor] using hmetric
  refine ⟨hpositive, heq, ?_, ?_⟩
  · intro x
    rw [heq, metricScalarAt_scaleMetric, hterminal.1 x]
    rw [show 3 - 2 * s = 3 * (1 - 2 * s / 3) by ring]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  · intro x v w hvw
    rw [heq, Geometry.Riemannian.sectionalCurvature_scaleMetric, hterminal.2 x v w hvw]
    rw [show 6 - 4 * s = 6 * (1 - 2 * s / 3) by ring]
    simp [div_eq_mul_inv, mul_comm]
-- End of recordLimit_backward_shrinking_metric

include hM hpos in
/-- Starting from the actual flow and its scalar records, terminal-time
compactness produces one limit with this metric at all times of each chosen slab. -/
theorem exists_backward_shrinking_record_limit :
    ∃ (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j),
      ∀ (a : ℝ) (ha : 0 < a), a < A →
        ∃ L : TerminalTimeLimit (recordFlowSeq hT P hD Q hsel A hA N hN) a ha,
          ∀ s ∈ Icc (-a) 0, ∃ hp : 0 < 1 - 2 * s / 3,
            L.metric s = scaleMetric (1 - 2 * s / 3) hp (L.metric 0) := by
  obtain ⟨N, hN, hlimits⟩ := recordFlowSeq_compactness hT hM hpos P hD Q hsel A hA
  refine ⟨N, hN, fun a ha haA => ?_⟩
  obtain ⟨L⟩ := hlimits a ha haA
  refine ⟨L, fun s hs => ?_⟩
  obtain ⟨hp, hmetric, _, _⟩ :=
    recordLimit_backward_shrinking_metric hT hM hpos P hD Q hsel A hA N hN L s hs
  exact ⟨hp, hmetric⟩

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
