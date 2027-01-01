/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterHardened
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceExamples

/-!
# Non-vacuity of the hardened local flow-limit adapter

Every theorem of `LocalFlowLimitAdapterHardened` is applied to a concrete local flow limit, with
its conclusion kept in the statement.

- The constant sequence of the static flat circle (`staticCircleLimit`, from
  `Bamler.MetricFlow.SmoothConvergence.Examples.staticCircle_localFlowLimit`, window `[0, 1]`):
  the Ricci flow equation of the pull-backs (`staticCircle_isSolutionOn_pullback`), the
  convergence of the backward Euclidean scalar-potential jets on a non-empty compact set
  (`staticCircle_tendstoUniformlyOn_potential_jets`), uniform time continuity of the limit
  (`staticCircle_exists_limit_dist_lt`), lifted base points (`staticCircle_exists_lift`) and a
  connected relatively compact ball with the restricted convergence and equations
  (`staticCircle_ball`).
- The static flat circle at the moving base times `1/(i + 1) → 0` through the shift adapter
  (`staticCircleShiftLimit`): convergence in original time (`staticCircle_tendsto_recentred`) and
  the time-preserving spacetime maps with their metric pull-back identity
  (`staticCircle_spacetimeMap`).
- The static flat line through the terminal one-sided variant
  (`flatLine_backward_localFlowLimit`), with the equation of its pull-backs on the backward
  window and its convergence on `[-1/2, 0]` (`flatLine_backward_pullback`).
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open Bamler.StdParabolic.StaticCircle Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlow.SmoothConvergence.Examples
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.HardenedExamples

/-- The type of local flow limits of the constant sequence of the static flat circle on the window
`[-1, 1]` (convergence on `[0, 1]`), capture radius `1`, ball radius `8`. -/
abbrev StaticCircleLimit :=
  LocalFlowLimit (M := fun _ : ℕ => AddCircle (1 : ℝ)) (fun _ => staticCircle)
    (fun _ => (0 : AddCircle (1 : ℝ))) (show (-1 : ℝ) < 1 by norm_num) 1 8

/-- A local flow limit of the constant sequence of the static flat circle. -/
def staticCircleLimit : StaticCircleLimit :=
  Classical.choice staticCircle_localFlowLimit

/-- **The pull-backs of the static circle are Ricci flows**, over the whole window `[-1, 1]` and
over the convergence window `[0, 1]` (`isSolutionOn_pullback`, `isSolutionOn_pullback_window`). -/
theorem staticCircle_isSolutionOn_pullback (k : ℕ) :
    IsSolutionOn (toSolutionOn (staticCircleLimit.pullback k)
        (RealTimeInterval.closed (-1) 1 (by norm_num))) ∧
      IsSolutionOn (toSolutionOn (staticCircleLimit.pullback k)
        (RealTimeInterval.closed ((-1 + 1) / 2) 1 (by norm_num))) :=
  ⟨staticCircleLimit.isSolutionOn_pullback k (isSolutionOn_staticCircle (by norm_num)),
    staticCircleLimit.isSolutionOn_pullback_window k
      (isSolutionOn_staticCircle (show (-1 : ℝ) < 1 by norm_num))
      (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩) (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩)⟩

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Schauder in
/-- **The backward scalar-potential jets of the static circle's pull-backs converge**
(`tendstoUniformlyOn_backward_coefficient_jets`, third conjunct), with `c = 1/4`, `B = 1`, the
working time set `J = [1/4, 1/2] ⊆ (0, 3/4)` and `K` the chart image of the base point (both
non-empty). -/
theorem staticCircle_tendstoUniformlyOn_potential_jets (p : staticCircleLimit.domain)
    (q m : ℕ) :
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ m (fun w => iteratedDerivWithin q
        (fun σ => parabolicChartPotentialCoefficient (I := 𝓘(ℝ, ℝ))
          (fun σ' x => -metricScalarAt (staticCircleLimit.pullback n (1 - σ')) x) p
          (parabolicPoint σ w)) (Icc (1 / 4) (1 / 2)) z.1) z.2)
      (fun z => iteratedFDeriv ℝ m (fun w => iteratedDerivWithin q
        (fun σ => parabolicChartPotentialCoefficient (I := 𝓘(ℝ, ℝ))
          (fun σ' x => -metricScalarAt (staticCircleLimit.limit (1 - σ')) x) p
          (parabolicPoint σ w)) (Icc (1 / 4) (1 / 2)) z.1) z.2) atTop
      (Icc (1 / 4 : ℝ) (1 / 2) ×ˢ {toEuclidean (extChartAt 𝓘(ℝ, ℝ) p p)}) := by
  have hKt : ({toEuclidean (extChartAt 𝓘(ℝ, ℝ) p p)} :
      Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ)))) ⊆
      (toEuclidean (E := ℝ)).symm ⁻¹' (extChartAt 𝓘(ℝ, ℝ) p).target := by
    rw [singleton_subset_iff, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target p
  exact (staticCircleLimit.tendstoUniformlyOn_backward_coefficient_jets
    (D := RealTimeInterval.closed (-1) 1 (by norm_num))
    (fun _ => isSolutionOn_staticCircle (show (-1 : ℝ) < 1 by norm_num))
    (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩) (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
    (c := 1 / 4) (J := Icc (1 / 4) (1 / 2)) (K := {toEuclidean (extChartAt 𝓘(ℝ, ℝ) p p)})
    (by norm_num) (by norm_num) 1 p (uniqueDiffOn_Icc (by norm_num)) isCompact_Icc
    (fun _ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) isCompact_singleton hKt q m).2.2

/-- **The static circle's limit flow is uniformly continuous in time** in every `C^m` norm on
compacts, on `[1/2, 1]` (`exists_limit_dist_lt`, via `continuousOn_limit_dist`). -/
theorem staticCircle_exists_limit_dist_lt {K : Set staticCircleLimit.domain} (hK : IsCompact K)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Icc (1 / 2 : ℝ) 1, ∀ σ' ∈ Icc (1 / 2 : ℝ) 1, |σ - σ'| < δ →
      metricDerivNormSupOn K m (staticCircleLimit.limit σ) (staticCircleLimit.limit σ')
        (staticCircleLimit.metric.restrictOpen staticCircleLimit.domain) < ε :=
  staticCircleLimit.exists_limit_dist_lt (by norm_num) (by norm_num) hK m hε

/-- **Lifted base points of the static circle subconverge** (`exists_subseq_tendsto_lift`, via
`exists_mem_domain_chart_eq`): the base points lift to the domain, and a subsequence of the lifts
converges in the closure of the domain. -/
theorem staticCircle_exists_lift :
    ∃ q : ℕ → staticCircleLimit.Q, (∀ k, q k ∈ staticCircleLimit.domain ∧
      ((staticCircleLimit.chart k (q k) :
        connectedComponentOpen (I := 𝓘(ℝ, ℝ)) (0 : AddCircle (1 : ℝ))) : AddCircle (1 : ℝ)) =
          0) ∧
      ∃ qInf ∈ closure (staticCircleLimit.domain : Set staticCircleLimit.Q), ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 qInf) := by
  refine staticCircleLimit.exists_subseq_tendsto_lift (fun _ => 0) fun _ => ?_
  change riemannianEDistOf _ _ _ ≤ _
  rw [riemannianEDistOf_self]
  exact zero_le

/-- **A connected relatively compact ball of the static circle's limit** about the limit base
point (`exists_ball`), with its properties (`Ball.connectedSpace`, `Ball.isCompact_closure_image`,
`Ball.closure_image_subset_domain`, `Ball.limit_terminal`), the restricted equations
(`Ball.isSolutionOn_limit`, `Ball.isSolutionOn_pullback`) and the restricted convergence
(`Ball.tendsto`). -/
theorem staticCircle_ball :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ B : staticCircleLimit.Ball
      ⟨staticCircleLimit.center, staticCircleLimit.center_mem⟩ ρ,
      ConnectedSpace B.opens ∧
      IsCompact (closure (Subtype.val '' (B.opens : Set staticCircleLimit.domain) :
        Set staticCircleLimit.Q)) ∧
      closure (Subtype.val '' (B.opens : Set staticCircleLimit.domain) :
        Set staticCircleLimit.Q) ⊆ (staticCircleLimit.domain : Set staticCircleLimit.Q) ∧
      (staticCircleLimit.limit 1).restrictOpen B.opens =
        (staticCircleLimit.metric.restrictOpen staticCircleLimit.domain).restrictOpen B.opens ∧
      IsSolutionOn (toSolutionOn (fun v => (staticCircleLimit.limit v).restrictOpen B.opens)
        (RealTimeInterval.closed ((-1 + 1) / 2) 1 (by norm_num))) ∧
      (∀ k, IsSolutionOn (toSolutionOn (fun v => (staticCircleLimit.pullback k v).restrictOpen
        B.opens) (RealTimeInterval.closed (-1) 1 (by norm_num)))) ∧
      ∀ K : Set B.opens, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc ((-1 + 1) / 2 : ℝ) 1,
          metricDerivNormSupOn K m ((staticCircleLimit.pullback k v).restrictOpen B.opens)
            ((staticCircleLimit.limit v).restrictOpen B.opens)
            ((staticCircleLimit.metric.restrictOpen staticCircleLimit.domain).restrictOpen
              B.opens) < ε := by
  obtain ⟨ρ₀, hρ₀, hB⟩ :=
    staticCircleLimit.exists_ball ⟨staticCircleLimit.center, staticCircleLimit.center_mem⟩
  obtain ⟨B⟩ := hB ρ₀ hρ₀ le_rfl
  exact ⟨ρ₀, hρ₀, B, B.connectedSpace, B.isCompact_closure_image,
    B.closure_image_subset_domain, B.limit_terminal, B.isSolutionOn_limit,
    fun k => B.isSolutionOn_pullback k (isSolutionOn_staticCircle (by norm_num)),
    fun K hK m ε hε => B.tendsto K hK m hε⟩

/-- **The shift adapter applies to the static circle at the moving base times `1/(i + 1)`**, on
the window `[-1, 1/3]`, capture radius `1`, ball radius `8`. -/
theorem staticCircle_shift_localFlowLimit :
    Nonempty (LocalFlowLimit (M := fun _ : ℕ => AddCircle (1 : ℝ))
      (fun i σ => staticCircle (σ + 1 / ((i : ℝ) + 1))) (fun _ => (0 : AddCircle (1 : ℝ)))
      (show (-1 : ℝ) < 1 / 3 by norm_num) 1 8) := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  have hK : IsCompact (riemannianClosedBallOf (staticCircle 1) (0 : AddCircle (1 : ℝ)) 1) :=
    (Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  obtain ⟨κ, hκ, hvol⟩ := exists_allCentre_volume_of_isCompact (staticCircle 1) hK one_pos
  refine exists_localFlowLimit_of_isRicciFlowOn_shift (M := fun _ : ℕ => AddCircle (1 : ℝ))
    (fun _ => staticCircle) (fun _ => 0) (fun i => 1 / ((i : ℝ) + 1)) one_pos
    (fun _ => isRicciFlowOn_staticCircle.mono (subset_univ _)) zero_le_one one_pos
    (by norm_num) hκ one_pos (by norm_num)
    (Eventually.of_forall fun _ => (Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact)
    (Eventually.of_forall fun _ v _ x _ => ?_) (Eventually.of_forall fun _ x hx => hvol x hx)
  rw [curvDerivNorm_staticCircle]
  exact zero_le_one

/-- The type of local flow limits of the static circle at the moving base times `1/(i + 1)`. -/
abbrev StaticCircleShiftLimit :=
  LocalFlowLimit (M := fun _ : ℕ => AddCircle (1 : ℝ))
    (fun i σ => staticCircle (σ + 1 / ((i : ℝ) + 1))) (fun _ => (0 : AddCircle (1 : ℝ)))
    (show (-1 : ℝ) < 1 / 3 by norm_num) 1 8

/-- A local flow limit of the static circle at the moving base times `1/(i + 1)`. -/
def staticCircleShiftLimit : StaticCircleShiftLimit :=
  Classical.choice staticCircle_shift_localFlowLimit

/-- **Re-centring at the moving base times `1/(i + 1) → 0`** (`tendsto_recentred`, via
`tendsto_pullback_shift_of_lt` and `tendsto_pullback_shift`): in original time `v`, the pull-backs
`pullback k (v - 1/(sub k + 1))` of the static circle at time `v` converge to `limit v`, uniformly
on `[-1/4, 1/4]`. -/
theorem staticCircle_tendsto_recentred {K : Set staticCircleShiftLimit.domain} (hK : IsCompact K)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      metricDerivNormSupOn K m
        (staticCircleShiftLimit.pullback k (v - 1 / ((staticCircleShiftLimit.sub k : ℝ) + 1)))
        (staticCircleShiftLimit.limit v)
        (staticCircleShiftLimit.metric.restrictOpen staticCircleShiftLimit.domain) < ε := by
  obtain ⟨N, hN⟩ := staticCircleShiftLimit.tendsto_recentred (g := fun _ => staticCircle)
    (τ := fun i => 1 / ((i : ℝ) + 1)) (τInf := 0) tendsto_one_div_add_atTop_nhds_zero_nat
    (c := -(1 / 4)) (d := 1 / 4) (by norm_num) (by norm_num) hK m hε
  refine ⟨N, fun k hk v hv => ?_⟩
  have h := hN k hk v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rwa [sub_zero] at h

/-- **The time-preserving spacetime maps of the moving-base-time limit**
(`spacetimeMap`): injective (`injective_spacetimeMap`), smooth (`contMDiff_spacetimeMap`),
time-preserving (`spacetimeMap_snd`), sending the limit base point to the base point
(`spacetimeMap_center`), and pulling the static circle at original time `v` back to
`pullback k (v - 1/(sub k + 1))` (`pullback_inner_spacetimeMap`, via
`pullback_inner_recentred`). -/
theorem staticCircle_spacetimeMap (k : ℕ) :
    Function.Injective (staticCircleShiftLimit.spacetimeMap k) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (staticCircleShiftLimit.spacetimeMap k) ∧
      (∀ p, (staticCircleShiftLimit.spacetimeMap k p).2 = p.2) ∧
      (∀ v, staticCircleShiftLimit.spacetimeMap k
        (⟨staticCircleShiftLimit.center, staticCircleShiftLimit.center_mem⟩, v) = (0, v)) ∧
      ∀ (x : staticCircleShiftLimit.domain) (v : ℝ) (a b : TangentSpace 𝓘(ℝ, ℝ) x),
        (staticCircleShiftLimit.pullback k
            (v - 1 / ((staticCircleShiftLimit.sub k : ℝ) + 1))).inner x a b =
          (staticCircle (staticCircleShiftLimit.spacetimeMap k (x, v)).2).inner
            (staticCircleShiftLimit.spacetimeMap k (x, v)).1
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (staticCircleShiftLimit.chart k)
              (x : staticCircleShiftLimit.Q) a)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (staticCircleShiftLimit.chart k)
              (x : staticCircleShiftLimit.Q) b) :=
  ⟨staticCircleShiftLimit.injective_spacetimeMap k,
    staticCircleShiftLimit.contMDiff_spacetimeMap k,
    staticCircleShiftLimit.spacetimeMap_snd k, staticCircleShiftLimit.spacetimeMap_center k,
    fun x v a b => staticCircleShiftLimit.pullback_inner_spacetimeMap (g := fun _ => staticCircle)
      (τ := fun i => 1 / ((i : ℝ) + 1)) k x v a b⟩

/-- **The terminal one-sided variant applies to the static flat line**
(`exists_localFlowLimit_of_backward_bounds`), using only the backward half `[-1, 0]` of its chart
bounds: the restricted backward shifted flows subconverge on `[-1/2, 0]` with capture radius
`1/8` and ball radius `3/4`. -/
theorem flatLine_backward_localFlowLimit : Nonempty (LocalFlowLimit
    (M := fun _ : ℕ => baseBall flatLine.metric flatLine.time flatLine.point 1)
    (fun _ => (backwardBallSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
      (pow_pos one_pos 2)).base.metric)
    (fun _ => baseBallCenter flatLine.metric flatLine.time flatLine.point one_pos)
    (neg_lt_zero.2 (pow_pos one_pos 2)) (1 / 8) (3 * 1 / 4)) := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨by simp⟩
  obtain ⟨α, hα, hb⟩ := flatLine_bounds
  exact exists_localFlowLimit_of_backward_bounds (fun _ => flatLine.metric)
    (fun _ => flatLine.time) (fun _ => flatLine.point) one_pos hα
    (fun _ => hb.isRicciFlowOn.mono (Icc_subset_Icc le_rfl
      (le_add_of_nonneg_right (sq_nonneg _))))
    (fun _ => hb.isCompact_closure)
    (fun _ v hv z hz => hb.curvature v ⟨hv.1, hv.2.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
      z hz)
    (fun _ => hb.volume)

/-- **The terminal one-sided limit of the flat line, used**: its pull-backs are Ricci flows over
the backward window `[-1, 0]` (`isSolutionOn_pullback` with `isSolutionOn_backwardBallSolution`),
and they converge on `[-1/2, 0]` (`window_backward`). -/
theorem flatLine_backward_pullback :
    ∃ L : LocalFlowLimit
      (M := fun _ : ℕ => baseBall flatLine.metric flatLine.time flatLine.point 1)
      (fun _ => (backwardBallSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
        (pow_pos one_pos 2)).base.metric)
      (fun _ => baseBallCenter flatLine.metric flatLine.time flatLine.point one_pos)
      (neg_lt_zero.2 (pow_pos one_pos 2)) (1 / 8) (3 * 1 / 4),
      (∀ k, IsSolutionOn (toSolutionOn (L.pullback k)
        (RealTimeInterval.closed (-(1 ^ 2)) 0 (by norm_num)))) ∧
      ∀ K : Set L.domain, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (-(1 ^ 2 / 2) : ℝ) 0,
          metricDerivNormSupOn K m (L.pullback k v) (L.limit v)
            (L.metric.restrictOpen L.domain) < ε := by
  obtain ⟨L⟩ := flatLine_backward_localFlowLimit
  obtain ⟨α, hα, hb⟩ := flatLine_bounds
  refine ⟨L, fun k => L.isSolutionOn_pullback k (isSolutionOn_backwardBallSolution
    (g := flatLine.metric) (t₀ := flatLine.time) (y := flatLine.point) (r := 1)
    (pow_pos one_pos 2) (hb.isRicciFlowOn.mono (Icc_subset_Icc le_rfl
      (le_add_of_nonneg_right (sq_nonneg _))))), fun K hK m ε hε => ?_⟩
  obtain ⟨N, hN⟩ := L.tendsto K hK m ε hε
  refine ⟨N, fun k hk v hv => hN k hk v ?_⟩
  rwa [window_backward]

end RicciFlow.Geometry.LocalFlowLimitAdapter.HardenedExamples

end
