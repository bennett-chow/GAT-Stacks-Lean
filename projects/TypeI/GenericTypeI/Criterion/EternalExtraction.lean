module

public import GenericTypeI.Criterion.Exclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarNoncollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Invariance
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.ParabolicTerminalBall
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.AncientPointedFlowLimit
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-!
# Eternal extraction: analytic inputs and the repaired point-picking interface

This file is the packet's `EternalExtraction` module.  The unconditional endpoint
`eternalExtraction` is **not** proved here; the file isolates the missing common eternal limit and
proves the following unconditional inputs.

* `maximalFlow_isSolutionOn` and `maximalFlow_spatialNoLocalCollapsing`: the maximal flow is a
  solution on its whole maximal interval, so Perelman's noncollapsing theorem gives one constant
  on all of `[0, T(g0))`.
* `PointPickingDataMax` and `typeII_point_picking_max`: the point-picking theorem's global
  maximum property of `eq:pick`, which `PointPickingData` omits.
* `pointPicking_global_curvature_bound` and `pointPicking_global_eq_pick`: the global form of
  `eq:pick` at every point.
* `critMetric`, `rescaledPointedSeq`, `rescaled_hcompact`, `rescaled_hvol`, `rescaled_hsol`
  and `rescaled_hjets`: the hypotheses of
  `exists_ancient_pointed_flow_limit_of_local_solutions` for the parabolically rescaled
  point-picking sequence.
* `eternalExtractionMax` and its endpoint chain: the `Extraction`/`Exclusion` argument over the
  repaired datum, conditional on the common eternal limit.
-/


@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Criterion (E3 I3)

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

local instance sigmaCompactSpaceOpensManifold {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold I3 ∞ M] [SigmaCompactSpace M]
    (U : TopologicalSpace.Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (I := I3) U.isOpen)

attribute [local instance] EternalLimit.topology EternalLimit.charted EternalLimit.smooth
  EternalLimit.sigmaCompact EternalLimit.t2 EternalLimit.connected
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- The maximal flow metric is a Ricci-flow solution on the whole maximal interval
`[0, T(g0))`.  This is the local-to-global assembly of the defining property of
`maximalFlowMetric`: near each regular time a `FlowTo` ending beyond that time agrees
with the maximal flow. -/
theorem maximalFlow_isSolutionOn
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤) :
    let T : ℝ := (maximalTime g0).toReal
    let hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
    IsSolutionOn ({ base.metric := maximalFlowMetric (I := I3) (M := M) g0 } :
      SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) := by
  let T : ℝ := (maximalTime g0).toReal
  let hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  let S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT) :=
    { base := { metric := maximalFlowMetric (I := I3) (M := M) g0 } }
  apply isSolutionOn_of_local_time_restrictions (S := S)
  intro t ht
  have htT : t < T := ht.2
  have hlt : ENNReal.ofReal t < maximalTime g0 := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr htT
  let T' : ℝ := flowEndAfter (I := I3) (M := M) g0 hlt
  let F : FlowTo (I := I3) (M := M) g0 T' := flowAfter (I := I3) (M := M) g0 hlt
  have htT' : t < T' := flowEndAfter_gt (I := I3) (M := M) g0 hlt
  refine ⟨Set.Ioo (t - 1) T', isOpen_Ioo, ⟨by linarith, htT'⟩,
    RealTimeInterval.closedOpen 0 T' F.time_pos, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨hs.1.1, hs.2.2⟩
  · intro s hs
    exact ⟨hs.1.1, hs.2.2⟩
  · change IsSolutionOn ({ base.metric := maximalFlowMetric (I := I3) (M := M) g0 } :
      SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T' F.time_pos))
    refine F.isSolution.congr_metric ?_
    intro s hs
    exact (maximalFlowMetric_eq_flow (I := I3) (M := M) g0 F hs.1 hs.2).symm

/-- Perelman's finite-time noncollapsing on the maximal flow, with the maximal interval
`[0, T(g0))` as the time domain.  This is the uniform version needed by the rescaled
point-picking sequence: the constant does not depend on the terminal time. -/
theorem maximalFlow_spatialNoLocalCollapsing
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [ConnectedSpace M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {rho : ℝ} (hrho : 0 < rho) :
    let T : ℝ := (maximalTime g0).toReal
    let hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
    SpatialNoLocalCollapsing
      ({ base.metric := maximalFlowMetric (I := I3) (M := M) g0 } :
        SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) rho := by
  let T : ℝ := (maximalTime g0).toReal
  let hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  exact spatialNoLocalCollapsing_three (I := I3) (M := M) hT
    ({ base.metric := maximalFlowMetric (I := I3) (M := M) g0 } :
      SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (maximalFlow_isSolutionOn (M := M) g0 hfin) hdim hrho


/-- **Repaired point-picking interface.**  `PointPickingData` records the curvature bound of
`eq:pick` only at the basepoint `p j`; the point-picking theorem
(`Criterion/PointPicking.lean:100-101`) also proves the *global* maximum property
`(T j - z.1) * |Rm|(z) ≤ A j` for every `z` with `0 ≤ z.1 ≤ T j`.  That global bound is what
the rescaled-flow extraction needs (it gives `|Rm| ≤ A j/(A j - s)` at every point, hence the
curvature control in the noncollapsing and Shi steps).  This definition records it. -/
def PointPickingDataMax {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric I3 M) (Tj : ℕ → ℝ)
    (p : ℕ → M) (t Q A : ℕ → ℝ) : Prop :=
  PointPickingData g0 Tj p t Q A ∧
    ∀ j, ∀ z : ℝ × M, 0 ≤ z.1 → z.1 ≤ Tj j →
      (Tj j - z.1) * curvatureNormAt g0 z.1 z.2 ≤ A j

/-- The point-picking theorem supplies the repaired data, including the global maximum
property that `PointPickingData` omits. -/
theorem typeII_point_picking_max {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [Nonempty M]
    (g0 : SmoothRiemannianMetric I3 M) (hII : HasTypeIISingularity g0)
    (Tj : ℕ → ℝ) (hTj0 : ∀ j, 0 ≤ Tj j)
    (hTjT : ∀ j, Tj j < (maximalTime g0).toReal)
    (hTj : Tendsto Tj atTop (𝓝 (maximalTime g0).toReal)) :
    ∃ (p : ℕ → M) (t : ℕ → ℝ) (Q A : ℕ → ℝ),
      PointPickingDataMax g0 Tj p t Q A := by
  obtain ⟨p, t, Q, A, ht, hQdef, hAdef, hmax, hQnn, hQlim, hAlim, htlim, hQtlim,
    hbound⟩ := typeII_point_picking (M := M) g0 hII Tj hTj0 hTjT hTj
  refine ⟨p, t, Q, A, ?_, hmax⟩
  exact ⟨fun j => ⟨hTj0 j, hTjT j⟩, hTj, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim,
    hQtlim, hbound⟩



/-- The repaired point-picking datum gives the global `eq:pick` curvature bound at time `t j`:
every point of `M` has `|Rm| ≤ Q j`.  This is the bound that `PointPickingData` omits and that
the rescaled-flow compactness arguments need. -/
theorem pointPicking_global_curvature_bound
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {g0 : SmoothRiemannianMetric I3 M} {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j) :
    ∀ᶠ j in atTop, ∀ x : M, curvatureNormAt g0 (t j) x ≤ Q j := by
  obtain ⟨hTj, hTjlim, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩ := hpp.1
  filter_upwards [hAlim.eventually (eventually_gt_atTop 0)] with j hApos
  have hTtpos : 0 < Tj j - t j := by
    have hprod : 0 < (Tj j - t j) * Q j := by
      rwa [← hAdef j]
    exact pos_of_mul_pos_left hprod (le_of_lt (hQ j))
  intro x
  have hmaxj := hpp.2 j (t j, x) (ht j).1 (ht j).2
  have hdiv : curvatureNormAt g0 (t j) x ≤ A j / (Tj j - t j) := by
    rw [le_div_iff₀ hTtpos]
    simpa only [mul_comm] using hmaxj
  have hratio : A j / (Tj j - t j) = Q j := by
    rw [hAdef j]
    field_simp [ne_of_gt hTtpos]
  exact hdiv.trans_eq hratio

/-- The parabolically rescaled metric `Q j • g(t j + s / Q j)` of the point-picking
sequence. -/
noncomputable def critMetric {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I3 M]
    (g0 : SmoothRiemannianMetric I3 M) (t : ℕ → ℝ) (Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j)
    (j : ℕ) (s : ℝ) : SmoothRiemannianMetric I3 M :=
  scaleMetric (I := I3) (Q j) (hQ j)
    (maximalFlowMetric (I := I3) (M := M) g0 (t j + s / Q j))

@[simp] theorem critMetric_zero {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I3 M]
    (g0 : SmoothRiemannianMetric I3 M) (t : ℕ → ℝ) (Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j)
    (j : ℕ) :
    critMetric (M := M) g0 t Q hQ j 0 =
      scaleMetric (I := I3) (Q j) (hQ j)
        (maximalFlowMetric (I := I3) (M := M) g0 (t j)) := by
  simp [critMetric]

/-- The pointed Riemannian sequence of time-zero rescaled metrics used by the ancient
compactness theorem. -/
noncomputable def rescaledPointedSeq {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (p : ℕ → M) (t : ℕ → ℝ) (Q : ℕ → ℝ)
    (hQ : ∀ j, 0 < Q j) : PointedRiemannianSeq.{u, 0, 0} (I := I3) where
  obj j :=
    { M := M
      topology := inferInstance
      charted := inferInstance
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := p j
      metric := critMetric (M := M) g0 t Q hQ j 0 }


/-- The **global** form of `eq:pick`: the curvature bound holds at every point, not only at
the basepoint.  This is the content of the point-picking maximum that `PointPickingData`
omits. -/
theorem pointPicking_global_eq_pick
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {g0 : SmoothRiemannianMetric I3 M} {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j) :
    ∀ j, ∀ s : ℝ, -Q j * t j ≤ s → s < A j → ∀ x : M,
      (Q j)⁻¹ * curvatureNormAt g0 (t j + s / Q j) x ≤ A j / (A j - s) := by
  obtain ⟨hTj, hTjlim, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩ := hpp.1
  intro j s hslo hshi x
  have hz0 : 0 ≤ t j + s / Q j := by
    have hdiv : (-Q j * t j) / Q j ≤ s / Q j :=
      div_le_div_of_nonneg_right hslo (hQ j).le
    have hleft : (-Q j * t j) / Q j = -t j := by
      field_simp [ne_of_gt (hQ j)]
    rw [hleft] at hdiv
    linarith
  have hsQ : s / Q j < Tj j - t j := by
    rw [div_lt_iff₀ (hQ j)]
    calc
      s < A j := hshi
      _ = (Tj j - t j) * Q j := hAdef j
  have hzT : t j + s / Q j ≤ Tj j := by linarith
  have hmaxj := hpp.2 j (t j + s / Q j, x) hz0 hzT
  have hcoefpos : 0 < Tj j - (t j + s / Q j) := by linarith
  have hnn : 0 ≤ curvatureNormAt g0 (t j + s / Q j) x :=
    curvatureNormAt_nonneg g0 (t j + s / Q j) x
  have h2 : curvatureNormAt g0 (t j + s / Q j) x / Q j ≤
      (Tj j - t j) / (Tj j - (t j + s / Q j)) := by
    rw [div_le_iff₀ (hQ j)]
    have hmul : (Tj j - t j) / (Tj j - (t j + s / Q j)) * Q j =
        ((Tj j - t j) * Q j) / (Tj j - (t j + s / Q j)) := by
      field_simp [ne_of_gt hcoefpos]
    rw [hmul, le_div_iff₀ hcoefpos]
    calc
      curvatureNormAt g0 (t j + s / Q j) x * (Tj j - (t j + s / Q j))
          = (Tj j - (t j + s / Q j)) * curvatureNormAt g0 (t j + s / Q j) x := by
            ring
      _ ≤ A j := hmaxj
      _ = (Tj j - t j) * Q j := hAdef j
  have hEq : (Tj j - t j) / (Tj j - (t j + s / Q j)) = A j / (A j - s) := by
    rw [hAdef j]
    have hq : Q j ≠ 0 := ne_of_gt (hQ j)
    field_simp [ne_of_gt hcoefpos, hq]
    ring
  calc
    (Q j)⁻¹ * curvatureNormAt g0 (t j + s / Q j) x
        = curvatureNormAt g0 (t j + s / Q j) x / Q j := by ring
    _ ≤ (Tj j - t j) / (Tj j - (t j + s / Q j)) := h2
    _ = A j / (A j - s) := hEq

/-- **The `hjets` hypothesis of the ancient compactness theorem** for the rescaled
point-picking sequence, derived from Shi's interior derivative estimates.  The global
`eq:pick` bound gives the curvature control `|Rm| ≤ 2 Q j` on the parabolic window, and the
Shi constant is uniform in `j` (it depends only on `k`, `m` and the fixed dimensional
constants). -/
theorem rescaled_hjets
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j) :
    ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : M,
        x ∈ riemannianClosedBallOf (I := I3) (M := M)
          (critMetric (M := M) g0 t Q hQ j 0) (p j) ((k + 1 : ℕ) : ℝ) →
        curvDerivNorm (I := I3) (M := M) m (critMetric (M := M) g0 t Q hQ j s) x ≤ B := by
  intro k m
  let θ : ℝ := 2 * ((k + 1 : ℕ) : ℝ)
  let r : ℝ := 4 * ((k + 1 : ℕ) : ℝ)
  let K : ℝ := 2
  let B : ℝ := shiLocalUniformBound (Module.finrank ℝ E3) m (K * (θ / 4))
    ((r / (4 * Real.exp ((Module.finrank ℝ E3 : ℝ) ^ 2 * K * θ))) * Real.sqrt K /
      (4 * Real.exp ((Module.finrank ℝ E3 : ℝ) ^ 2 * K * (θ / 4)))) *
    K / Real.sqrt (θ / 4) ^ m
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hθpos : 0 < θ := by dsimp only [θ]; positivity
  have hrpos : 0 < r := by dsimp only [r]; positivity
  have hKpos : 0 < K := by dsimp only [K]; norm_num
  refine ⟨B, ?_, ?_⟩
  · dsimp only [B]
    refine div_nonneg ?_ (pow_nonneg (Real.sqrt_nonneg (θ / 4)) m)
    exact mul_nonneg
      (shiLocalUniformBound_nonneg (Module.finrank ℝ E3) m (K * (θ / 4))
        ((r / (4 * Real.exp ((Module.finrank ℝ E3 : ℝ) ^ 2 * K * θ))) * Real.sqrt K /
          (4 * Real.exp ((Module.finrank ℝ E3 : ℝ) ^ 2 * K * (θ / 4))))) hKpos.le
  obtain ⟨hTj, hTjlim, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩ := hpp.1
  filter_upwards [hQtlim.eventually (eventually_ge_atTop θ),
    hAlim.eventually (eventually_ge_atTop (2 * θ))] with j hQT hA2
  intro s hs x hx
  have hslo : -θ ≤ s := by
    have hk : ((k + 1 : ℕ) : ℝ) ≤ θ := by
      dsimp only [θ]
      have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    linarith [hs.1]
  have hshi0 : s ≤ 0 := hs.2
  have hQt : θ ≤ Q j * t j := hQT
  have hnegQt : -Q j * t j ≤ s := by linarith
  have hsA : s < A j := by linarith
  have hboundj := pointPicking_global_eq_pick (M := M) hpp hQ j s hnegQt hsA x
  have hratio : A j / (A j - s) ≤ 2 := by
    have hApos : 0 < A j := by linarith
    have hAs : 0 < A j - s := by linarith
    rw [div_le_iff₀ hAs]
    linarith
  have hRm : curvatureNormAt g0 (t j + s / Q j) x ≤ 2 * Q j := by
    have h1 : (Q j)⁻¹ * curvatureNormAt g0 (t j + s / Q j) x ≤ 2 :=
      hboundj.trans hratio
    calc
      curvatureNormAt g0 (t j + s / Q j) x
          = ((Q j)⁻¹ * Q j) * curvatureNormAt g0 (t j + s / Q j) x := by
            rw [inv_mul_cancel₀ (ne_of_gt (hQ j)), one_mul]
      _ = ((Q j)⁻¹ * curvatureNormAt g0 (t j + s / Q j) x) * Q j := by ring
      _ ≤ 2 * Q j := mul_le_mul_of_nonneg_right h1 (hQ j).le
  have hlt : ENNReal.ofReal (t j) < maximalTime g0 := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne)).mpr
      (lt_of_le_of_lt (ht j).2 (hTj j).2)
  let T' : ℝ := flowEndAfter (I := I3) (M := M) g0 hlt
  let F : FlowTo (I := I3) (M := M) g0 T' := flowAfter (I := I3) (M := M) g0 hlt
  have htT' : t j < T' := flowEndAfter_gt (I := I3) (M := M) g0 hlt
  have hu0 : 0 ≤ t j + s / Q j := by
    have hdiv : -(θ / Q j) ≤ s / Q j := by
      have h := div_le_div_of_nonneg_right hslo (hQ j).le
      convert h using 1; ring
    have hdiv' : θ / Q j ≤ t j := by
      rw [div_le_iff₀ (hQ j)]
      linarith
    linarith
  have huT' : t j + s / Q j < T' := by
    have hdiv : s / Q j ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hshi0 (hQ j).le
    linarith
  have hcarrier : Icc (t j - θ / Q j) (t j) ⊆
      (RealTimeInterval.closedOpen 0 T' F.time_pos).carrier := by
    intro u hu
    refine ⟨?_, ?_⟩
    · have hdiv : θ / Q j ≤ t j := by
        rw [div_le_iff₀ (hQ j)]
        linarith
      linarith [hu.1]
    · exact lt_of_le_of_lt hu.2 htT'
  have hregular : Ioo (t j - θ / Q j) (t j) ⊆
      (RealTimeInterval.closedOpen 0 T' F.time_pos).regular := by
    intro u hu
    refine ⟨?_, ?_⟩
    · have hdiv : θ / Q j ≤ t j := by
        rw [div_le_iff₀ (hQ j)]
        linarith
      linarith [hu.1]
    · exact lt_of_le_of_lt (le_of_lt hu.2) htT'
  have hcompact : IsCompact (riemannianClosedBallOf (I := I3) (M := M)
      (F.S.base.metric (t j)) (p j) (r / Real.sqrt (Q j))) :=
    (RiemannianMetricComplete.of_compact (F.S.base.metric (t j))).closedEBall_isCompact
      (p j) (r / Real.sqrt (Q j))
  have hcurv : ∀ u ∈ Icc (t j - θ / Q j) (t j),
      ∀ y ∈ riemannianClosedBallOf (I := I3) (M := M)
        (F.S.base.metric (t j)) (p j) (r / Real.sqrt (Q j)),
        curvDerivNormSq (I := I3) (M := M) 0 (F.S.base.metric u) y ≤ (K * Q j) ^ 2 := by
    intro u hu y hy
    have hu0' : 0 ≤ u := by
      have hdiv : θ / Q j ≤ t j := by
        rw [div_le_iff₀ (hQ j)]
        linarith
      linarith [hu.1]
    have huT' : u < T' := lt_of_le_of_lt hu.2 htT'
    have hmetric_u : F.S.base.metric u = maximalFlowMetric (I := I3) (M := M) g0 u :=
      (maximalFlowMetric_eq_flow (I := I3) (M := M) g0 F hu0' huT').symm
    let su : ℝ := (u - t j) * Q j
    have hsu_mem : su ∈ Icc (-θ) 0 := by
      constructor
      · have hdiv : -(θ / Q j) ≤ u - t j := by linarith [hu.1]
        have hmul : -θ ≤ (u - t j) * Q j := by
          have h := mul_le_mul_of_nonneg_right hdiv (hQ j).le
          have hleft : -(θ / Q j) * Q j = -θ := by
            field_simp [ne_of_gt (hQ j)]
          rwa [hleft] at h
        dsimp only [su]
        exact hmul
      · have hu_le : u ≤ t j := hu.2
        dsimp only [su]
        nlinarith [hQ j]
    have hu_eq : t j + su / Q j = u := by
      dsimp only [su]
      field_simp [ne_of_gt (hQ j)]
      ring
    have hneg : -Q j * t j ≤ su := by
      have h1 : -θ ≤ su := hsu_mem.1
      have h2 : -Q j * t j ≤ -θ := by linarith
      linarith
    have hsuA : su < A j := by
      have h1 : su ≤ 0 := hsu_mem.2
      linarith
    have hboundu := pointPicking_global_eq_pick (M := M) hpp hQ j su hneg hsuA y
    have hratio : A j / (A j - su) ≤ 2 := by
      have hApos : 0 < A j := by linarith
      have hAs : 0 < A j - su := by linarith
      rw [div_le_iff₀ hAs]
      nlinarith [hApos, hsu_mem.2, hA2]
    have hRm : curvatureNormAt g0 u y ≤ 2 * Q j := by
      have h1 : (Q j)⁻¹ * curvatureNormAt g0 u y ≤ 2 := by
        rw [← hu_eq]
        exact hboundu.trans hratio
      calc
        curvatureNormAt g0 u y
            = ((Q j)⁻¹ * Q j) * curvatureNormAt g0 u y := by
              rw [inv_mul_cancel₀ (ne_of_gt (hQ j)), one_mul]
        _ = ((Q j)⁻¹ * curvatureNormAt g0 u y) * Q j := by ring
        _ ≤ 2 * Q j := mul_le_mul_of_nonneg_right h1 (hQ j).le
    have hsq : curvDerivNormSq 0 (F.S.base.metric u) y =
        curvDerivNorm 0 (F.S.base.metric u) y ^ 2 := by
      rw [curvDerivNorm]
      exact (Real.sq_sqrt (by
        unfold curvDerivNormSq
        exact Tensor0SBundle.normSq0S_nonneg (I := I3) (M := M) (F.S.base.metric u) y 4
          (metricRm04 (I := I3) (M := M) (F.S.base.metric u) y))).symm
    have hcurv_eq : curvDerivNorm 0 (F.S.base.metric u) y =
        curvatureNormAt g0 u y := by
      rw [hmetric_u]
      rfl
    rw [hsq, hcurv_eq]
    dsimp only [K]
    nlinarith [hRm, curvatureNormAt_nonneg g0 u y]
  obtain ⟨-, -, -, hshi⟩ := shi_curvDerivNorm_parabolicClosedWindow_on_terminal_ball
    (I := I3) (M := M) (S := F.S) F.isSolution (T := t j) (Q := Q j) (θ := θ)
    (K := K) (r := r) (hQ j) hθpos (by dsimp only [K]; norm_num) hrpos
    hcarrier hregular (p j) hcompact hcurv
  have hss : s ∈ Icc (-(θ / 2)) 0 := by
    have hθ : θ / 2 = ((k + 1 : ℕ) : ℝ) := by dsimp only [θ]; ring
    constructor
    · rw [hθ]
      exact hs.1
    · exact hs.2
  have hreq : ((k + 1 : ℕ) : ℝ) = r / 4 := by dsimp only [r]; ring
  have hxB : x ∈ riemannianClosedBallOf (I := I3) (M := M)
      ((F.S.parabolicClosedWindow (t j) (Q j) θ (hQ j) hθpos.le).base.metric 0)
      (p j) (r / 4) := by
    rw [SolutionOn.parabolicClosedWindow_metric_zero]
    rw [← SolutionOn.family_metric]
    rw [← maximalFlowMetric_eq_flow (I := I3) (M := M) g0 F (ht j).1 htT']
    have hx'' : x ∈ riemannianClosedBallOf (I := I3) (M := M)
        (scaleMetric (I := I3) (Q j) (hQ j)
          (maximalFlowMetric (I := I3) (M := M) g0 (t j))) (p j) (r / 4) := by
      simpa only [critMetric_zero, hreq] using hx
    have hsqrt : Real.sqrt (Q j) * ((r / 4) / Real.sqrt (Q j)) = r / 4 := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (hQ j))]
    rw [← hsqrt, riemannianClosedBallOf_scaleMetric]
    rw [← hsqrt, riemannianClosedBallOf_scaleMetric] at hx''
    exact hx''
  have hboundS := hshi m s hss x hxB
  have hmetric_eq : critMetric (M := M) g0 t Q hQ j s =
      (F.S.parabolicClosedWindow (t j) (Q j) θ (hQ j) hθpos.le).base.metric s := by
    dsimp only [critMetric]
    rw [SolutionOn.parabolicClosedWindow_metric]
    rw [maximalFlowMetric_eq_flow (I := I3) (M := M) g0 F hu0 huT']
    rfl
  rw [hmetric_eq]
  exact hboundS

/-- **`hsol` for the rescaled sequence.**  For every `k`, eventually the rescaled metric is a
Ricci-flow solution on `[-(k+2), 0]`.  It is the restriction of
`parabolicSolution` of the maximal flow at time `t j` and scale `Q j`; the parabolic window
contains `[-(k+2), 0]` because `Q j * t j → ∞` and `t j → T`. -/
theorem rescaled_hsol
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j) (k : ℕ) :
    ∀ᶠ j in atTop, IsSolutionOn ({ base.metric := critMetric (M := M) g0 t Q hQ j } :
      SolutionOn (I := I3) (M := M)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
          (neg_nonpos.mpr (Nat.cast_nonneg _)))) := by
  obtain ⟨hTj, hTjlim, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩ := hpp.1
  let T : ℝ := (maximalTime g0).toReal
  have hTpos : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  let S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hTpos) :=
    { base := { metric := maximalFlowMetric (I := I3) (M := M) g0 } }
  have hS : IsSolutionOn S := maximalFlow_isSolutionOn (M := M) g0 hfin
  filter_upwards [hQtlim.eventually (eventually_ge_atTop ((k + 2 : ℕ) : ℝ))] with j hQT
  have htmem : t j ∈ (RealTimeInterval.closedOpen 0 T hTpos).carrier :=
    ⟨(ht j).1, lt_of_le_of_lt (ht j).2 (hTj j).2⟩
  let P : SolutionOn (I := I3) (M := M)
      (parabolicInterval (RealTimeInterval.closedOpen 0 T hTpos) (t j) (Q j) htmem) :=
    parabolicSolution (I := I3) S (t j) (Q j) (hQ j) htmem
  have hP : IsSolutionOn P :=
    parabolicSolution_isSolutionOn (I := I3) S hS (t j) (Q j) (hQ j) htmem
  have hcarrier : (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
      (neg_nonpos.mpr (Nat.cast_nonneg _))).carrier ⊆
      (parabolicInterval (RealTimeInterval.closedOpen 0 T hTpos) (t j) (Q j) htmem).carrier := by
    rw [parabolicInterval_closedOpen_carrier hTpos (hQ j) htmem]
    intro s hs
    refine ⟨?_, ?_⟩
    · have h1 : -((k + 2 : ℕ) : ℝ) ≤ s := hs.1
      have h2 : -((k + 2 : ℕ) : ℝ) ≥ -(Q j * t j) := by
        have : ((k + 2 : ℕ) : ℝ) ≤ Q j * t j := hQT
        linarith
      linarith
    · have hTt : 0 < T - t j := sub_pos.mpr (lt_of_le_of_lt (ht j).2 (hTj j).2)
      have hQpos : 0 < Q j := hQ j
      nlinarith [hs.2]
  have hregular : (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
      (neg_nonpos.mpr (Nat.cast_nonneg _))).regular ⊆
      (parabolicInterval (RealTimeInterval.closedOpen 0 T hTpos) (t j) (Q j) htmem).regular := by
    rw [parabolicInterval_closedOpen_regular hTpos (hQ j) htmem]
    intro s hs
    refine ⟨?_, ?_⟩
    · have h1 : -((k + 2 : ℕ) : ℝ) < s := hs.1
      have h2 : -((k + 2 : ℕ) : ℝ) ≥ -(Q j * t j) := by
        have : ((k + 2 : ℕ) : ℝ) ≤ Q j * t j := hQT
        linarith
      linarith
    · have hTt : 0 < T - t j := sub_pos.mpr (lt_of_le_of_lt (ht j).2 (hTj j).2)
      have hQpos : 0 < Q j := hQ j
      nlinarith [hs.2]
  have hres := isSolutionOn_timeRestrict (I := I3) (S := P) hP hcarrier hregular
  change IsSolutionOn ({ base.metric := critMetric (M := M) g0 t Q hQ j } :
    SolutionOn (I := I3) (M := M)
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
        (neg_nonpos.mpr (Nat.cast_nonneg _))))
  exact hres

/-- **`hcompact` for the rescaled sequence.**  The rescaled metrics live on the compact
manifold `M`, so their closed balls are compact. -/
theorem rescaled_hcompact
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (p : ℕ → M) (t : ℕ → ℝ) (Q : ℕ → ℝ)
    (hQ : ∀ j, 0 < Q j) :
    ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop,
      IsCompact (riemannianClosedBallOf (I := I3) (M := M)
        (critMetric (M := M) g0 t Q hQ j 0) (p j) R) := by
  intro R hR
  filter_upwards with j
  exact (RiemannianMetricComplete.of_compact
    (critMetric (M := M) g0 t Q hQ j 0)).closedEBall_isCompact (p j) R

namespace PointPickingDataMax

/-- Reindexing repaired point-picking data along `j ↦ j + N`. -/
theorem shift {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
    {g0 : SmoothRiemannianMetric I3 M} {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax g0 Tj p t Q A) (N : ℕ) :
    PointPickingDataMax g0 (fun j => Tj (j + N)) (fun j => p (j + N))
      (fun j => t (j + N)) (fun j => Q (j + N)) (fun j => A (j + N)) :=
  ⟨hpp.1.shift N, fun j z hz0 hzT => hpp.2 (j + N) z hz0 hzT⟩

end PointPickingDataMax

/-- The extraction hypothesis with the **repaired** point-picking interface.  This is the
statement that the point-picking theorem actually feeds: the global maximum property
`(T j - t) * |Rm| ≤ A j` is available, so the `eq:pick` curvature bound holds at every point. -/
def eternalExtractionMax : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [Nonempty M]
    (g0 : SmoothRiemannianMetric I3 M), HasTypeIISingularity g0 →
      ∀ (Tj : ℕ → ℝ) (p : ℕ → M) (t Q A : ℕ → ℝ)
        (hpp : PointPickingDataMax g0 Tj p t Q A)
        (hQ : ∀ j, 0 < Q j), Nonempty (EternalLimit g0 Tj p t Q A hpp.1 hQ)

/-- The bridge form with the repaired point-picking interface. -/
def eternalLimitBridgeMax : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [Nonempty M]
    (g0 : SmoothRiemannianMetric I3 M),
    HasTypeIISingularity g0 →
      ∀ (Tj : ℕ → ℝ) (p : ℕ → M) (t Q A : ℕ → ℝ),
        PointPickingDataMax g0 Tj p t Q A → ∀ hQ : ∀ j, 0 < Q j,
          ∃ (f : ℕ → ℕ), StrictMono f ∧
            BryantLimitAlong g0 (p ∘ f) (t ∘ f) (Q ∘ f) (fun j => hQ (f j))

/-- The repaired extraction yields the repaired bridge, by the same transport argument as
`eternalLimitBridge_of_eternalExtraction`. -/
theorem eternalLimitBridgeMax_of_eternalExtractionMax (hEx : eternalExtractionMax.{u}) :
    eternalLimitBridgeMax.{u} := by
  intro M _ _ _ _ _ _ _ g0 hII Tj p t Q A hpp hQ
  obtain ⟨E⟩ := hEx (M := M) g0 hII Tj p t Q A hpp hQ
  obtain ⟨h, f, hB, Φ, hΦ⟩ := E.bryant_isometry
  exact ⟨E.subseq, E.strictMono,
    bryantLimitAlong_of_limitN (g0 := g0) (p := p ∘ E.subseq) (t := t ∘ E.subseq)
      (Q := Q ∘ E.subseq) (hQ := fun j => hQ (E.subseq j)) (G := E.metric)
      (p₀ := E.basepoint) (φ := E.maps) (fun j => ⟨E.base_mem j, E.base_eq j⟩)
      E.exhausts E.compares ⟨h, f, hB, Φ, hΦ⟩⟩

/-- **Type II singularities produce a Bryant blow-up**, with the repaired point-picking
interface.  This is the exact adaptation of
`hasBryantBlowUp_of_hasTypeIISingularity_extraction` to the data supplied by
`typeII_point_picking_max`. -/
theorem hasBryantBlowUp_of_hasTypeIISingularity_extractionMax
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    (hEx : eternalExtractionMax.{u}) (g0 : SmoothRiemannianMetric I3 M)
    (hII : HasTypeIISingularity g0) : HasBryantBlowUp g0 := by
  have hfin : maximalTime g0 < ⊤ := hII.1
  have hTpos : 0 < (maximalTime g0).toReal :=
    ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  obtain ⟨Tj, hTj, hTjlim⟩ := exists_regularTimes hTpos
  obtain ⟨p, t, Q, A, hppMax⟩ :=
    typeII_point_picking_max (M := M) g0 hII Tj (fun j => (hTj j).1)
      (fun j => (hTj j).2) hTjlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (PointPickingData.eventually_scale_pos hppMax.1)
  have hppMax' := hppMax.shift N
  have hQ' : ∀ j, 0 < Q (j + N) := fun j => hN (j + N) (by omega)
  obtain ⟨E⟩ := hEx (M := M) g0 hII _ _ _ _ _ hppMax' hQ'
  obtain ⟨h, f, hB, Φ, hΦ⟩ := E.bryant_isometry
  have hlim : BryantLimitAlong g0 ((fun j => p (j + N)) ∘ E.subseq)
      ((fun j => t (j + N)) ∘ E.subseq) ((fun j => Q (j + N)) ∘ E.subseq)
      (fun j => hQ' (E.subseq j)) :=
    bryantLimitAlong_of_limitN (g0 := g0) (G := E.metric) (p₀ := E.basepoint)
      (φ := E.maps) (fun j => ⟨E.base_mem j, E.base_eq j⟩) E.exhausts E.compares
      ⟨h, f, hB, Φ, hΦ⟩
  exact hasBryantBlowUp_of_bryantLimitAlong g0
    ((fun j => Tj (j + N)) ∘ E.subseq) ((fun j => p (j + N)) ∘ E.subseq)
    ((fun j => t (j + N)) ∘ E.subseq) ((fun j => Q (j + N)) ∘ E.subseq)
    ((fun j => A (j + N)) ∘ E.subseq) (hppMax'.1.comp E.strictMono)
    (fun j => hQ' (E.subseq j)) hfin hlim

/-- Theorem `thm:criterion`(1) from the repaired extraction hypothesis, including the
empty-manifold case. -/
theorem hasTypeIISingularity_iff_hasBryantBlowUp_extractionMax
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M]
    (hEx : eternalExtractionMax.{u}) (g0 : SmoothRiemannianMetric I3 M) :
    HasBryantBlowUp g0 ↔ HasTypeIISingularity g0 := by
  constructor
  · exact hasTypeIISingularity_of_hasBryantBlowUp g0
  · intro hII
    rcases isEmpty_or_nonempty M with hE | hN
    · exact absurd hII (not_hasTypeIISingularity_of_isEmpty hE g0)
    · exact @hasBryantBlowUp_of_hasTypeIISingularity_extractionMax M _ _ _ _ _ hN hEx g0 hII

/-- Theorem `thm:criterion`(1) from the repaired extraction hypothesis. -/
theorem thmCriterionPart1_of_eternalExtractionMax
    (hEx : eternalExtractionMax.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    ThmCriterionPart1Statement M := by
  unfold ThmCriterionPart1Statement
  intro g
  exact hasTypeIISingularity_iff_hasBryantBlowUp_extractionMax hEx g.toMetric


/-- **The `hvol` hypothesis of the ancient compactness theorem**, derived from the repaired
point-picking datum.  At the rescaled time zero the rescaled metric is
`Q j • g(t j)` and the global `eq:pick` bound gives `|Rm| ≤ 1` at every point, so
Perelman's noncollapsing on the maximal flow transfers to the rescaled metric with the
explicit ball/volume scaling. -/
theorem rescaled_hvol
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [ConnectedSpace M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j) :
    ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ j in atTop,
        ∀ x ∈ riemannianClosedBallOf (I := I3) (M := M)
          (scaleMetric (I := I3) (Q j) (hQ j)
            (maximalFlowMetric (I := I3) (M := M) g0 (t j))) (p j) r,
          ENNReal.ofReal (κ * a ^ Module.finrank ℝ E3) ≤
            riemannianVolumeMeasure (I := I3) (M := M)
              (scaleMetric (I := I3) (Q j) (hQ j)
                (maximalFlowMetric (I := I3) (M := M) g0 (t j)))
              (riemannianBallOf (I := I3) (M := M)
                (scaleMetric (I := I3) (Q j) (hQ j)
                  (maximalFlowMetric (I := I3) (M := M) g0 (t j))) x a) := by
  intro r R hr hrR C hC
  let a : ℝ := min ((R - r) / 2) (1 / (C + 1))
  have ha : 0 < a := by
    dsimp only [a]
    exact lt_min (by linarith) (by positivity)
  have haR : a ≤ R := by
    have h1 : a ≤ (R - r) / 2 := min_le_left _ _
    linarith
  have ha1 : a ≤ 1 := by
    have h1 : a ≤ 1 / (C + 1) := min_le_right _ _
    have h2 : 1 / (C + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact h1.trans h2
  have haC : a ^ 4 * C ^ 2 ≤ 1 := by
    have h2 : a ≤ 1 / (C + 1) := min_le_right _ _
    have h1 : a * (C + 1) ≤ 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).mp h2
    have h2' : a * C ≤ 1 := by nlinarith [ha.le, hC]
    have h3 : a ^ 4 * C ^ 2 = (a * C) ^ 2 * a ^ 2 := by ring
    have h4 : (a * C) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg ha.le hC) h2'
    have h5 : a ^ 2 ≤ 1 := by nlinarith [ha.le, ha1]
    rw [h3]
    nlinarith [h4, h5, sq_nonneg (a * C), sq_nonneg a]
  obtain ⟨κ, hκ, hbelow⟩ :=
    maximalFlow_spatialNoLocalCollapsing (M := M) g0 hfin (rho := R) (lt_trans hr hrR)
  have haHalf : a ≤ (R - r) / 2 := min_le_left _ _
  refine ⟨a, κ, ha, hκ, by linarith, haC, ?_⟩
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  obtain ⟨hTj, hTjlim, ht, hQdef, hAdef, hQnn, hQlim, hAlim, htlim, hQtlim, hbound⟩ := hpp.1
  have hfinT : 0 < (maximalTime g0).toReal :=
    ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  filter_upwards [pointPicking_global_curvature_bound (M := M) hpp hQ,
    hQlim.eventually (eventually_ge_atTop 1)] with j hcurvj hQj1
  intro x hx
  let S : SolutionOn (I := I3) (M := M)
      (RealTimeInterval.closedOpen 0 (maximalTime g0).toReal hfinT) :=
    { base := { metric := maximalFlowMetric (I := I3) (M := M) g0 } }
  let time : RealTimeInterval.FlowTime
      (RealTimeInterval.closedOpen 0 (maximalTime g0).toReal hfinT) :=
    ⟨t j, ⟨(ht j).1, lt_of_le_of_lt (ht j).2 (hTj j).2⟩⟩
  let b : ℝ := a / Real.sqrt (Q j)
  have hbpos : 0 < b := div_pos ha (Real.sqrt_pos.mpr (hQ j))
  have hsqrt1 : 1 ≤ Real.sqrt (Q j) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hQj1
  have hbR : b ≤ R := by
    have hb_a : b ≤ a := by
      dsimp only [b]
      exact div_le_self ha.le hsqrt1
    exact hb_a.trans haR
  let B : FlowMetricBall S time := ⟨x, b, hbpos⟩
  have hB : B.IsSpatiallyRmControlled := by
    intro y hy
    have hrm : FlowMetricBall.rmNormSq S (time : ℝ) y = curvatureNormAt g0 (t j) y ^ 2 := by
      unfold FlowMetricBall.rmNormSq curvatureNormAt
      exact (Real.sq_sqrt (Tensor0SBundle.normSq0S_nonneg (I := I3) (M := M)
        (maximalFlowMetric (I := I3) (M := M) g0 (t j)) y 4
        (metricRm04 (I := I3) (M := M)
          (maximalFlowMetric (I := I3) (M := M) g0 (t j)) y))).symm
    rw [hrm]
    have hle : curvatureNormAt g0 (t j) y ≤ Q j := hcurvj y
    have hb4 : b ^ 4 = a ^ 4 / (Q j) ^ 2 := by
      dsimp only [b]
      rw [div_pow]
      congr 1
      rw [show (Real.sqrt (Q j)) ^ 4 = ((Real.sqrt (Q j)) ^ 2) ^ 2 by ring]
      rw [Real.sq_sqrt (hQ j).le]
    rw [hb4]
    have hQ2 : 0 < (Q j) ^ 2 := sq_pos_of_pos (hQ j)
    rw [div_mul_eq_mul_div, div_le_iff₀ hQ2]
    have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ ha.le ha1
    have hsq : curvatureNormAt g0 (t j) y ^ 2 ≤ (Q j) ^ 2 :=
      pow_le_pow_left₀ (curvatureNormAt_nonneg g0 (t j) y) hle 2
    nlinarith [ha4, hsq, sq_nonneg (Q j)]
  have hBvol := hbelow.2 time B hbR hB
  have hvol_eq : B.volume =
      riemannianVolumeMeasure (I := I3) (M := M)
        (maximalFlowMetric (I := I3) (M := M) g0 (t j))
        (riemannianBallOf (I := I3) (M := M)
          (maximalFlowMetric (I := I3) (M := M) g0 (t j)) x b) := by
    rw [FlowMetricBall.volume_eq_riemannianVolumeMeasure]
    rfl
  have hball : riemannianBallOf (I := I3) (M := M)
      (scaleMetric (I := I3) (Q j) (hQ j)
        (maximalFlowMetric (I := I3) (M := M) g0 (t j))) x a =
      riemannianBallOf (I := I3) (M := M)
        (maximalFlowMetric (I := I3) (M := M) g0 (t j)) x b := by
    have h := riemannianBallOf_scaleMetric (I := I3) (M := M) (Q j) (hQ j)
      (maximalFlowMetric (I := I3) (M := M) g0 (t j)) x b
    have hsb : Real.sqrt (Q j) * b = a := by
      dsimp only [b]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (hQ j))]
    rw [hsb] at h
    exact h
  have hvolscale := volume_scale_apply (I := I3) (M := M) (Q j) (hQ j)
    (maximalFlowMetric (I := I3) (M := M) g0 (t j))
    (riemannianBallOf (I := I3) (M := M)
      (maximalFlowMetric (I := I3) (M := M) g0 (t j)) x b)
  rw [hball, hvolscale]
  have hstep : ENNReal.ofReal (Real.sqrt (Q j)) ^ Module.finrank ℝ E3 *
      (ENNReal.ofReal κ * ENNReal.ofReal b ^ Module.finrank ℝ E3) ≤
      ENNReal.ofReal (Real.sqrt (Q j)) ^ Module.finrank ℝ E3 * B.volume :=
    mul_le_mul_of_nonneg_left hBvol.2 (by positivity : (0 : ℝ≥0∞) ≤ _)
  rw [hvol_eq] at hstep
  rw [hdim] at hstep ⊢
  have hsb : Real.sqrt (Q j) * b = a := by
    dsimp only [b]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hQ j))]
  have hreal : (Real.sqrt (Q j)) ^ 3 * (κ * b ^ 3) = κ * a ^ 3 := by
    rw [← hsb]
    ring
  have hpow : (ENNReal.ofReal (Real.sqrt (Q j)) : ℝ≥0∞) ^ 3 *
      (ENNReal.ofReal κ * ENNReal.ofReal b ^ 3) =
      ENNReal.ofReal κ * ENNReal.ofReal a ^ 3 := by
    calc
      (ENNReal.ofReal (Real.sqrt (Q j)) : ℝ≥0∞) ^ 3 *
          (ENNReal.ofReal κ * ENNReal.ofReal b ^ 3)
          = ENNReal.ofReal ((Real.sqrt (Q j)) ^ 3 * (κ * b ^ 3)) := by
            rw [ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg (Q j)) 3),
              ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hbpos.le]
            rw [ENNReal.ofReal_pow (Real.sqrt_nonneg (Q j))]
      _ = ENNReal.ofReal (κ * a ^ 3) := by rw [hreal]
      _ = ENNReal.ofReal κ * ENNReal.ofReal a ^ 3 := by
            rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow ha.le]
  rw [hpow] at hstep
  rw [← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul hκ.le] at hstep
  exact hstep

/-- **The ancient limit of the rescaled point-picking sequence.**  This applies
`exists_ancient_pointed_flow_limit_of_local_solutions` with `W k n = ⊤` and the local solutions
equal to the restricted rescaled metrics.  The conclusion records the limit manifold, its
comparison maps, the canonical metric-convergence data, completeness and connectedness. -/
theorem ancientLimit_of_pointPickingMax
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [ConnectedSpace M] [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} (I := I3))
        (F : PointedRiemannianConvergenceMaps (I := I3)
          (rescaledPointedSeq (M := M) g0 p t Q hQ) P f),
        (∃ C : MetricConvergenceData (I := I3) F,
          ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        MetricComplete (I := I3) P ∧
        (letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M) ∧
        ∃ G : ℝ → SmoothRiemannianMetric I3 P.M,
          G 0 = P.metric ∧
          IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.M)
            (RealTimeInterval.infiniteClosed 0 0 le_rfl)) := by
  let X := rescaledPointedSeq (M := M) g0 p t Q hQ
  let W : ∀ (_ : ℕ) (n : ℕ), TopologicalSpace.Opens M := fun _ _ => ⊤
  let h : ∀ k n, ℝ → SmoothRiemannianMetric I3 (W k n) := fun k n s =>
    (critMetric (M := M) g0 t Q hQ n s).restrictOpen ⊤
  have hcompact : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (I := I3) (M := M)
        (X.obj n).metric (X.obj n).basepoint R) := by
    intro R hR
    exact rescaled_hcompact (M := M) g0 p t Q hQ R hR
  have hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop,
        ∀ x ∈ riemannianClosedBallOf (I := I3) (M := M)
          (X.obj n).metric (X.obj n).basepoint r,
          ENNReal.ofReal (κ * a ^ Module.finrank ℝ E3) ≤
            Integral.Measure.riemannianVolumeMeasure I3 (X.obj n).M (X.obj n).metric
              (riemannianBallOf (X.obj n).metric x a) := by
    intro r R hr hR C hC
    dsimp only [X, rescaledPointedSeq, critMetric]
    simp only [zero_div, add_zero]
    exact rescaled_hvol (M := M) g0 hfin hpp hQ r R hr hR C hC
  have hball : ∀ k : ℕ, ∀ᶠ n in atTop,
      riemannianClosedBallOf (I := I3) (M := M)
        (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) ⊆ W k n := by
    intro k
    filter_upwards with n x hx
    trivial
  have hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := I3) (M := W k n)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
          (neg_nonpos.mpr (Nat.cast_nonneg _)))) := by
    intro k
    filter_upwards [rescaled_hsol (M := M) g0 hfin hpp hQ k] with j hj
    exact isSolutionOn_restrictOpen (I := I3)
      ({ base.metric := critMetric (M := M) g0 t Q hQ j } :
        SolutionOn (I := I3) (M := M) (RealTimeInterval.closed
          (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))) hj ⊤
  have hzero : ∀ k : ℕ, ∀ᶠ n in atTop,
      h k n 0 = (X.obj n).metric.restrictOpen (W k n) := by
    intro k
    filter_upwards with n
    rfl
  have hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ u ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
        (x : M) ∈
          riemannianClosedBallOf (I := I3) (M := M)
            (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
        curvDerivNorm (I := I3) (M := W k n) m (h k n u) x ≤ B := by
    intro k m
    obtain ⟨B, hB, hb⟩ := rescaled_hjets (M := M) g0 hfin hpp hQ k m
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb] with j hj u hu x hx
    change (x : M) ∈ riemannianClosedBallOf (I := I3) (M := M)
      (critMetric (M := M) g0 t Q hQ j 0) (p j) ((k + 1 : ℕ) : ℝ) at hx
    rw [show h k j u = (critMetric (M := M) g0 t Q hQ j u).restrictOpen ⊤ from rfl]
    rw [curvDerivNorm_restrictOpen]
    exact hj u hu (x : M) hx
  have hcompat : ∀ k l : ℕ, ∀ᶠ n in atTop,
      ∀ u ∈ Icc (-((min k l + 1 : ℕ) : ℝ)) 0,
      (h k n u).restrictOpenOfSubset
        (inf_le_left : W k n ⊓ W l n ≤ W k n) =
      (h l n u).restrictOpenOfSubset
        (inf_le_right : W k n ⊓ W l n ≤ W l n) := by
    intro k l
    filter_upwards with n u hu
    rfl
  obtain ⟨f, hf, P, F, ⟨C, hC⟩, hPc, hPconn, hcapture, rest⟩ :=
    exists_ancient_pointed_flow_limit_of_local_solutions (I := I3)
      (X := X) hcompact hvol W h hball hsol hzero hjets hcompat
  obtain ⟨V, N, hV, hsource, φ, hφ, hφmap, G, hG0, hGsol, ψ, hψ, hconv⟩ := rest
  exact ⟨f, hf, P, F, ⟨C, hC⟩, hPc, hPconn, G, hG0, hGsol⟩

/-- The rescaled metric restricted to the open set `⊤`, the local solution used with
`W k n = ⊤` in the ancient compactness theorem. -/
noncomputable def univRescaledMetric {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I3 M]
    (g0 : SmoothRiemannianMetric I3 M) (t : ℕ → ℝ) (Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j)
    (j : ℕ) (s : ℝ) : SmoothRiemannianMetric I3 (⊤ : TopologicalSpace.Opens M) :=
  (critMetric (M := M) g0 t Q hQ j s).restrictOpen ⊤

/-- **`hzero`** for the local rescaled metric on `⊤`. -/
theorem rescaled_hzero {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (p : ℕ → M) (t : ℕ → ℝ) (Q : ℕ → ℝ)
    (hQ : ∀ j, 0 < Q j) (j : ℕ) :
    univRescaledMetric (M := M) g0 t Q hQ j 0 =
      ((rescaledPointedSeq (M := M) g0 p t Q hQ).obj j).metric.restrictOpen ⊤ := by
  rfl

/-- **`hcompat`** for the local rescaled metrics on `⊤`. -/
theorem rescaled_hcompat {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I3 M]
    (g0 : SmoothRiemannianMetric I3 M) (t : ℕ → ℝ) (Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j)
    (_k _l j : ℕ) :
    (univRescaledMetric (M := M) g0 t Q hQ j 0).restrictOpenOfSubset
        (inf_le_left : (⊤ : TopologicalSpace.Opens M) ⊓ ⊤ ≤ ⊤) =
      (univRescaledMetric (M := M) g0 t Q hQ j 0).restrictOpenOfSubset
        (inf_le_right : (⊤ : TopologicalSpace.Opens M) ⊓ ⊤ ≤ ⊤) := by
  rfl

/-- **`hball`** for the local rescaled data on `⊤`. -/
theorem rescaled_hball {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [IsManifold I3 1 M] [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (p : ℕ → M) (t : ℕ → ℝ) (Q : ℕ → ℝ)
    (hQ : ∀ j, 0 < Q j) (k : ℕ) :
    riemannianClosedBallOf (I := I3) (M := M)
      ((rescaledPointedSeq (M := M) g0 p t Q hQ).obj k).metric
      ((rescaledPointedSeq (M := M) g0 p t Q hQ).obj k).basepoint
      ((k + 1 : ℕ) : ℝ) ⊆ (⊤ : TopologicalSpace.Opens M) := by
  intro x hx
  trivial

end GenericTypeI
