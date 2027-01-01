/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.SolutionHeatEquation
import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound

/-! # A two-sided bound on `∂ₜ |Rm|²` along a Ricci flow

Leaf of child 4b-S (`ClosedRowShiTimeLipschitzStatement`,
`WeakBckwdsDevFinalWindowShiChildren.lean`).

Along a Ricci flow, at a regular time,
`∂ₜ|Rm|² = Ric * Rm * Rm + 2⟨∂ₜRm, Rm⟩` (`hasDerivWithinAt_normSq0S_of_metric_variation`)
and `∂ₜRm = tr ∇²Rm + Rm * Rm` (`rmResidual_cost`), so
`∂ₜ|Rm|² = (reaction) + 2⟨tr ∇²Rm, Rm⟩`. The reaction is bounded by
`c(n)|Rm|³` (`nablaKReactionAt_le`), the trace term by `2 n³ |∇²Rm| |Rm|`
(`trace_normSq_rank_le`, `abs_inner0S_le`). Unlike `towerHeatBoundOn_of_solution`, the bound is
two-sided and has no Laplacian term. The argument follows the proof of
`towerHeatBoundOn_of_solution` (level `k = 0`), replacing the Bochner split by the trace term.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators Topology
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {D : RealTimeInterval}
private local instance finalWindowShiRmDerivComplete : CompleteSpace E :=
  FiniteDimensional.complete ℝ E
private local instance finalWindowShiRmDerivC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance finalWindowShiRmDerivC2 : IsManifold I 2 M :=
  IsManifold.of_le (n := ∞) (by decide)

/-- **Two-sided bound on `∂ₜ|Rm|²`.** At a regular time `t` of a Ricci flow, `s ↦ |Rm|²(x, s)`
is differentiable at `t`, with derivative `d`,
`|d| ≤ c(n) |Rm|³ + 2 √(n⁶ |∇²Rm|²) |Rm|`, `c(n) = rmTowerCost n 0`. -/
theorem finalWindowShi_rmNormSq_hasDerivAt_abs_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    ∃ d : ℝ, HasDerivAt (fun s : ℝ => nablaKRm04NormSqIntrinsic (I := I) S 0 s x) d t ∧
      |d| ≤ rmTowerCost (Module.finrank ℝ E) 0 *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 0 t x) *
          nablaKRm04NormSqIntrinsic (I := I) S 0 t x +
        2 * (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (4 + 2) *
            nablaKRm04NormSqIntrinsic (I := I) S 2 t x) *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 0 t x)) := by
  classical
  let Idx := Fin (Module.finrank ℝ E)
  let tr : RealTimeInterval.RegularTime D := ⟨t, ht⟩
  obtain ⟨T, hTcost, hpoint⟩ := rmResidual_cost (I := I) S hS 0 tr
  obtain ⟨basis, horth, hcompDt⟩ := hpoint x
  let gInv : ℝ → Idx → Idx → ℝ := fun r =>
    basisInvMetric (I := I) (S.base.metric r) x basis
  have hinv : ∀ r : ℝ, MetricInverseInBasis (I := I) (S.base.metric r) x basis (gInv r) := by
    intro r
    simpa only [gInv] using basisInvMetric_isInverse (I := I) (S.base.metric r) x basis
  have hinvId : MetricInverseInBasis (I := I) (S.base.metric t) x basis
      (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) (S.base.metric t) basis horth
  have hgInv : gInv t = identityInvMetric (Idx := Idx) :=
    MetricInverseInBasis.unique (I := I) (S.base.metric t) x basis _ _ (hinv t) hinvId
  let ric : Idx → Idx → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (basis i) (basis j))
  have hgInvDt : ∀ i j : Idx,
      HasDerivWithinAt (fun r : ℝ => gInv r i j)
        (2 * (∑ p : Idx, ∑ q : Idx, gInv t i p * gInv t j q * ric p q)) D.carrier t := by
    intro i j
    let gdot : Idx → Idx → ℝ := fun p q => (-2 : ℝ) * ric p q
    have hraw : HasDerivAt (fun r : ℝ => gInv r i j)
        (-(∑ p : Idx, ∑ q : Idx, gInv t i p * gdot p q * gInv t q j)) t := by
      simpa only [gInv] using
        hasDerivAt_basisInvMetric (I := I) (fun r => S.base.metric r) gdot basis
          (fun p q => by
            change HasDerivAt
              (fun r => (S.family.metric r).inner x (basis p) (basis q))
              ((-2 : ℝ) * S.ricciAt t x (vec2 (I := I) (basis p) (basis q))) t
            exact metricDerivAt (I := I) S hS tr x (basis p) (basis q)) i j
    have hterm : (∑ p : Idx, ∑ q : Idx, gInv t i p * gdot p q * gInv t q j) =
        ∑ p : Idx, ∑ q : Idx, (-2 : ℝ) * (gInv t i p * gInv t j q * ric p q) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [gInv]
      rw [basisInvMetric_symm (I := I) (S.base.metric t) x basis q j]
      dsimp only [gdot]
      ring
    have hfactor : (∑ p : Idx, ∑ q : Idx, (-2 : ℝ) * (gInv t i p * gInv t j q * ric p q)) =
        (-2 : ℝ) * (∑ p : Idx, ∑ q : Idx, gInv t i p * gInv t j q * ric p q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    apply (hraw.congr_deriv ?_).hasDerivWithinAt
    rw [hterm, hfactor]
    ring
  let Tdot : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (4 + 0) x :=
    metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Idx))
        (nablaKRm04Field (I := I) S t (0 + 2) x) + T x
  have hT : ∀ I0 : Fin (4 + 0) → Idx,
      HasDerivWithinAt
        (fun r : ℝ => tensor0SComponent (I := I)
          (nablaKRm04Field (I := I) S r 0 x) (fun i => basis i) I0)
        (tensor0SComponent (I := I) Tdot (fun i => basis i) I0) D.carrier t := by
    intro I0
    simpa only [Tdot] using hcompDt I0
  have hdt :=
    hasDerivWithinAt_normSq0S_of_metric_variation (I := I)
      (s := 4 + 0) (x := x) (u := D.carrier) (t := t)
      (g := fun r : ℝ => S.base.metric r) (gInv := gInv)
      (gInvDt := fun i j => 2 * (∑ p : Idx, ∑ q : Idx, gInv t i p * gInv t j q * ric p q))
      (ric := ric) (T := fun r : ℝ => nablaKRm04Field (I := I) S r 0 x)
      (Tdt := fun I0 => tensor0SComponent (I := I) Tdot (fun i => basis i) I0)
      (Tdot := Tdot) (basis := basis) hinv hgInvDt hT (fun I0 => rfl) (fun i j => rfl)
  -- the reaction bound, as in `towerHeatBoundOn_of_solution`
  have hst (j : ℕ) : stNormSq (I := I) S (tr : ℝ) j x basis =
      nablaKRm04NormSqIntrinsic (I := I) S j t x := by
    change stNormSq (I := I) S t j x basis = _
    simpa only [stNormSq, nablaKRm04NormSqIntrinsic] using
      (compNormSqMulti_orthoBasis_eq_normSq0S (I := I) (S.base.metric t) basis horth
        (nablaKRm04Field (I := I) S t j x))
  have hresid : ∀ m : Fin (4 + 0) → Idx,
      |tensor0SComponent (I := I)
          (Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv t)
            (nablaKRm04Field (I := I) S t (0 + 2) x))
          (fun i => basis i) m| ≤
        rmResidualCost (Module.finrank ℝ E) 0 *
          ∑ j ∈ Finset.range (0 + 1),
            Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S j t x) *
            Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S (0 - j) t x) := by
    intro m
    have hcancel : Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv t)
        (nablaKRm04Field (I := I) S t (0 + 2) x) = T x := by
      rw [hgInv]
      dsimp only [Tdot]
      abel
    rw [hcancel]
    simpa only [hst, tensor0SComponent_apply] using
      hTcost.bound x basis (by simpa only [SolutionOn.family_metric] using horth) m
  have hlevel : compNormSqMulti (fun I0 : Fin (4 + 0) → Idx =>
      tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t 0 x)
        (fun i => basis i) I0) ≤ nablaKRm04NormSqIntrinsic (I := I) S 0 t x := by
    exact le_of_eq (by
      simpa only [tensor0SComponent_apply, nablaKRm04NormSqIntrinsic] using
        (compNormSqMulti_orthoBasis_eq_normSq0S (I := I) (S.base.metric t) basis horth
          (nablaKRm04Field (I := I) S t 0 x)))
  have hRic : ∀ p q : Idx, |ric p q| ≤
      (Fintype.card Idx : ℝ) * Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 0 t x) := by
    intro p q
    change |metricRicciAt (I := I) (S.base.metric t) x
        (vec2 (I := I) (basis p) (basis q))| ≤
      (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) *
        Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
          (metricRm04At (I := I) (S.base.metric t) x))
    exact metricRicciComp_le (I := I) (g := S.base.metric t) basis horth p q
  have hreact0 := nablaKReactionAt_le (I := I) S t x basis (gInv t) ric Tdot
    (nablaKRm04NormSqIntrinsic (I := I) S) horth hgInv hlevel hRic
    (rmResidualCost (Module.finrank ℝ E) 0) hTcost.nonneg hresid
  have hreact : |nablaKReactionAt (I := I) S 0 t x basis (gInv t) ric Tdot| ≤
      towerReactionSum (M := M) (nablaKRm04NormSqIntrinsic (I := I) S)
        (rmTowerCost (Module.finrank ℝ E) 0) 0 t x := by
    simpa only [rmTowerCost, Idx, Fintype.card_fin] using hreact0
  -- the reaction sum at level zero
  set u := nablaKRm04NormSqIntrinsic (I := I) S 0 t x with hu_def
  have hu : 0 ≤ u := nablaKRm04NormSqIntrinsic_nonneg (I := I) S 0 t x
  have hr : towerReactionSum (M := M) (nablaKRm04NormSqIntrinsic (I := I) S)
      (rmTowerCost (Module.finrank ℝ E) 0) 0 t x =
      rmTowerCost (Module.finrank ℝ E) 0 * Real.sqrt u * u := by
    simp only [towerReactionSum, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_zero]
    change _ * Real.sqrt u * Real.sqrt u * Real.sqrt u = _
    calc
      _ = rmTowerCost (Module.finrank ℝ E) 0 * Real.sqrt u * (Real.sqrt u) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hu]
  rw [hr] at hreact
  -- the trace term
  set Rm := nablaKRm04Field (I := I) S t 0 x with hRm
  set N2 := nablaKRm04Field (I := I) S t (0 + 2) x with hN2
  have htrace : metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Idx)) N2 =
      metricTraceFirstTwo0STensor (I := I) (S.base.metric t) N2 := by
    apply tensor0SSpace_ext
    intro v
    rw [metricTrace0S2TensorInBasis_apply, metricTraceFirstTwo0STensor_apply]
    exact metricTrace0S2InBasis_eq_metricTrace (I := I) (S.base.metric t) basis _ hinvId N2 v
  have htrn := trace_normSq_rank_le (I := I) (S.base.metric t) (s := 4) N2
  have hinner := abs_inner0S_le (I := I) (S.base.metric t) x 4
    (metricTraceFirstTwo0STensor (I := I) (S.base.metric t) N2) Rm
  have hN2n : normSq0S (I := I) (S.base.metric t) x (4 + 2) N2 =
      nablaKRm04NormSqIntrinsic (I := I) S 2 t x := rfl
  have hRmn : normSq0S (I := I) (S.base.metric t) x 4 Rm = u := rfl
  rw [hN2n] at htrn
  rw [hRmn] at hinner
  have hsq := Real.sqrt_le_sqrt htrn
  have hsub : inner0S (I := I) (S.base.metric t) x (4 + 0)
      (Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv t) N2) Rm =
      inner0S (I := I) (S.base.metric t) x (4 + 0) Tdot Rm -
        inner0S (I := I) (S.base.metric t) x (4 + 0)
          (metricTrace0S2TensorInBasis (I := I) basis (gInv t) N2) Rm := by
    simp only [inner0S, MetricFiberData.inner, map_sub, LinearMap.sub_apply]
  have hval : metricVariationContract (gInv t) ric
        (fun I0 => tensor0SComponent (I := I) Rm (fun i => basis i) I0)
        (fun J0 => tensor0SComponent (I := I) Rm (fun i => basis i) J0) +
      2 * inner0S (I := I) (S.base.metric t) x (4 + 0) Tdot Rm =
      nablaKReactionAt (I := I) S 0 t x basis (gInv t) ric Tdot +
        2 * inner0S (I := I) (S.base.metric t) x 4
          (metricTraceFirstTwo0STensor (I := I) (S.base.metric t) N2) Rm := by
    rw [nablaKReactionAt, ← hRm, ← hN2, hsub, hgInv, htrace]
    ring
  refine ⟨_, hdt.hasDerivAt (D.regular_mem_nhds ht), ?_⟩
  rw [hval]
  have hprod : |inner0S (I := I) (S.base.metric t) x 4
      (metricTraceFirstTwo0STensor (I := I) (S.base.metric t) N2) Rm| ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (4 + 2) *
        nablaKRm04NormSqIntrinsic (I := I) S 2 t x) * Real.sqrt u :=
    hinner.trans (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _))
  calc _ ≤ |nablaKReactionAt (I := I) S 0 t x basis (gInv t) ric Tdot| +
        |2 * inner0S (I := I) (S.base.metric t) x 4
          (metricTraceFirstTwo0STensor (I := I) (S.base.metric t) N2) Rm| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_two]
      linarith

end RicciFlow.Bamler.Structure
