module

public import GenericTypeI.Criterion.EternalExtraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.OpenExhaustion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.PointedLocalFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.OpenCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Seam
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiffeomorphComparison
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.ParabolicOfSpatialAncient
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.ClosedInterval
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Estimate.QuadraticForm
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.NormRestriction
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonGluing
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Defs
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
public import
 DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitNoncollapsing

/-!
# Unconditional proof of Theorem `thm:criterion` Part 1

This file completes the unconditional proof of Theorem `thm:criterion`(1) of
`paper/generic-type-i.tex` (`GenericTypeI.thmCriterionPart1 : ThmCriterionPart1Statement M`),
reducing to a clopen connected component `C` of `M`, extracting a common backward-and-forward
pointed smooth limit of the parabolically rescaled maximal flow, verifying all hypotheses of a
complete noncompact nonflat ancient `κ`-solution (`IsAncientKappaSolution`), applying the compact
and cylindrical exclusions together with `GenericTypeI.Blackbox.brendle_thm13` to identify the
limit with a Bryant steady soliton flow, and transporting the comparison maps back to `M`.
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
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology.PartialDiffeomorph
open DifferentialGeometry.Geometry.Metric.Comparison
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

attribute [local instance] EternalLimit.topology EternalLimit.charted EternalLimit.smooth
  EternalLimit.sigmaCompact EternalLimit.t2 EternalLimit.connected

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

section ConnectedReduction

private theorem exists_clopen_connectedComponent_subseq
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [CompactSpace M]
    (p : ℕ → M) :
    ∃ (C : TopologicalSpace.Opens M) (ι : ℕ → ℕ),
      StrictMono ι ∧ Nonempty C ∧ IsClosed (C : Set M) ∧ IsConnected (C : Set M) ∧
        ∀ k, p (ι k) ∈ (C : Set M) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E3 M
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun c : M => connectedComponent c) (fun _ => isOpen_connectedComponent)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  have hp : ∀ j : ℕ, ∃ c ∈ s, p j ∈ connectedComponent c := by
    intro j
    have hj : p j ∈ (⋃ c ∈ s, connectedComponent c) := hs (mem_univ (p j))
    simpa only [mem_iUnion, exists_prop] using hj
  choose c hcs hpc using hp
  have hex : ∃ c₀ ∈ s, {j : ℕ | c j = c₀}.Infinite := by
    by_contra hnone
    push Not at hnone
    have hfin : (⋃ c₀ ∈ s, {j : ℕ | c j = c₀}).Finite :=
      s.finite_toSet.biUnion fun c₀ hc₀ => hnone c₀ hc₀
    have huniv : (⋃ c₀ ∈ s, {j : ℕ | c j = c₀}) = univ := by
      ext j
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop, mem_univ, iff_true]
      exact ⟨c j, hcs j, rfl⟩
    rw [huniv] at hfin
    exact infinite_univ hfin
  obtain ⟨c₀, _, hnat⟩ := hex
  refine ⟨⟨connectedComponent c₀, isOpen_connectedComponent⟩,
    Nat.nth (· ∈ {j : ℕ | c j = c₀}), Nat.nth_strictMono hnat,
    ⟨⟨c₀, mem_connectedComponent⟩⟩, isClosed_connectedComponent,
    isConnected_connectedComponent, fun k => ?_⟩
  have hmem : c (Nat.nth (· ∈ {j : ℕ | c j = c₀}) k) = c₀ :=
    Nat.nth_mem_of_infinite hnat k
  have hpk := hpc (Nat.nth (· ∈ {j : ℕ | c j = c₀}) k)
  change p (Nat.nth (· ∈ {j | c j = c₀}) k) ∈ connectedComponent c₀
  rwa [hmem] at hpk

end ConnectedReduction

section ComponentFlow

private theorem curvDerivNorm_zero_scaleMetric
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [T2Space M] {c : ℝ} (hc : 0 < c) (g : SmoothRiemannianMetric I3 M) (x : M) :
    curvDerivNorm (I := I3) 0 (scaleMetric c hc g) x =
      c⁻¹ * curvDerivNorm (I := I3) 0 g x := by
  change Real.sqrt (curvDerivNormSq (I := I3) 0 (scaleMetric c hc g) x) =
    c⁻¹ * Real.sqrt (curvDerivNormSq (I := I3) 0 g x)
  rw [curvDerivNormSq_scaleMetric, zero_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hc).le]

private def compMaxFlowSol
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C] :
    SolutionOn (I := I3) (M := C)
      (RealTimeInterval.closedOpen 0 (maximalTime g0).toReal
        (ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne)) :=
  solutionOnRestrictOpen
    ({ base.metric := maximalFlowMetric (I := I3) (M := M) g0 } :
      SolutionOn (I := I3) (M := M)
        (RealTimeInterval.closedOpen 0 (maximalTime g0).toReal
          (ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne))) C

private theorem rescaled_window_and_curv_on_component
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax (M := M) g0 Tj p t Q A)
    (hQ : ∀ j, 0 < Q j)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C] :
    let T : ℝ := (maximalTime g0).toReal
    let hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
    let S_C := compMaxFlowSol g0 hfin C
    IsSolutionOn S_C ∧
      (∀ j : ℕ, t j ∈ (RealTimeInterval.closedOpen 0 T hT).carrier) ∧
      (∀ (j : ℕ) (htj : t j ∈ (RealTimeInterval.closedOpen 0 T hT).carrier) (s : ℝ),
        (parabolicSolution S_C (t j) (Q j) (hQ j) htj).base.metric s =
          (critMetric (M := M) g0 t Q hQ j s).restrictOpen C) ∧
      (∀ (k : ℕ), ∀ᶠ j in atTop,
        ∀ (htj : t j ∈ (RealTimeInterval.closedOpen 0 T hT).carrier),
        let D_j := parabolicInterval (RealTimeInterval.closedOpen 0 T hT) (t j) (Q j) htj
        Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆ D_j.carrier ∧
        Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆ D_j.regular ∧
        ∀ s ∈ Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ), ∀ x : C,
          curvDerivNorm 0
            ((critMetric (M := M) g0 t Q hQ j s).restrictOpen C) x ≤
            A j / (A j - s)) := by
  let T : ℝ := (maximalTime g0).toReal
  let hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  let S_M : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT) :=
    { base.metric := maximalFlowMetric (I := I3) (M := M) g0 }
  let S_C := compMaxFlowSol g0 hfin C
  have hS_M : IsSolutionOn S_M := maximalFlow_isSolutionOn g0 hfin
  have hS_C : IsSolutionOn S_C := isSolutionOn_restrictOpen S_M hS_M C
  obtain ⟨hTj, hTjlim, ht_bounds, hQdef, hAdef, hQnn, hQlim, hAlim, htlim,
    hQtlim, hbound⟩ := hpp.1
  have ht_mem : ∀ j : ℕ, t j ∈ (RealTimeInterval.closedOpen 0 T hT).carrier := fun j =>
    ⟨(ht_bounds j).1, (ht_bounds j).2.trans_lt (hTj j).2⟩
  refine ⟨hS_C, ht_mem, fun j htj s => ?_, fun k => ?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    change ((parabolicSolution S_C (t j) (Q j) (hQ j) htj).base.metric s).inner x v w =
      ((critMetric (M := M) g0 t Q hQ j s).restrictOpen C).inner x v w
    simp only [parabolicSolution_metric, S_C, compMaxFlowSol, solutionOnRestrictOpen,
      SmoothRiemannianMetric.restrictOpen_inner, scaleMetric_inner, critMetric, parabolicTime]
    rfl
  · have hQt_ev : ∀ᶠ j in atTop, ((k + 3 : ℕ) : ℝ) ≤ Q j * t j :=
      hQtlim.eventually_ge_atTop ((k + 3 : ℕ) : ℝ)
    have hA_ev : ∀ᶠ j in atTop, 2 * ((k + 2 : ℕ) : ℝ) + 1 ≤ A j :=
      hAlim.eventually_ge_atTop (2 * ((k + 2 : ℕ) : ℝ) + 1)
    filter_upwards [hQt_ev, hA_ev] with j hQtj hAj htj
    have hsub_reg :
        Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆
          (parabolicInterval (RealTimeInterval.closedOpen 0 T hT) (t j) (Q j) htj).regular := by
      intro s hs
      have hQtj' : -Q j * t j < s := by
        have hk2 : ((k + 2 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ) := by
          push_cast; linarith
        linarith [hs.1]
      have hslo : 0 < t j + s / Q j := by
        have hdiv : (-Q j * t j) / Q j < s / Q j :=
          div_lt_div_of_pos_right hQtj' (hQ j)
        have hl : (-Q j * t j) / Q j = -t j := by
          field_simp [ne_of_gt (hQ j)]
        linarith
      have hsAj : s < A j := by
        have hkpos : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg k.succ.succ
        linarith [hs.2]
      have hshi : t j + s / Q j < Tj j := by
        have hsQ : s / Q j < Tj j - t j := by
          rw [div_lt_iff₀ (hQ j)]
          calc s < A j := hsAj
            _ = (Tj j - t j) * Q j := hAdef j
        linarith
      exact ⟨hslo, hshi.trans (hTj j).2⟩
    refine ⟨hsub_reg.trans
      (parabolicInterval (RealTimeInterval.closedOpen 0 T hT) (t j) (Q j) htj).regular_subset,
      hsub_reg, fun s hs x => ?_⟩
    have hslo : -Q j * t j ≤ s := by
      have hk2 : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
      linarith [hs.1]
    have hsAj : s < A j := by
      have hkpos : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg k.succ.succ
      linarith [hs.2]
    have hpick := pointPicking_global_eq_pick hpp hQ j s hslo hsAj (x : M)
    rw [curvDerivNorm_restrictOpen]
    have hscale :
        curvDerivNorm (I := I3) 0 (critMetric (M := M) g0 t Q hQ j s) (x : M) =
          (Q j)⁻¹ * curvatureNormAt g0 (t j + s / Q j) (x : M) := by
      change curvDerivNorm 0 (scaleMetric (Q j) (hQ j)
        (maximalFlowMetric (I := I3) g0 (t j + s / Q j))) (x : M) = _
      rw [curvDerivNorm_zero_scaleMetric]
      rfl
    rw [hscale]
    exact hpick

private theorem shi_derivatives_on_component_subseq
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax (M := M) g0 Tj p t Q A)
    (hQ : ∀ j, 0 < Q j)
    (C : TopologicalSpace.Opens M) (hC_closed : IsClosed (C : Set M))
    [SigmaCompactSpace C] (ι : ℕ → ℕ) (hι : StrictMono ι) :
    ∀ (k m : ℕ) (R : ℝ), 0 < R →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
        ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ), ∀ x : C,
          curvDerivNorm (I := I3) m
            ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x ≤ B := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_closed.isCompact
  have ⟨hS_C, ht_mem, hmetric_eq, hwin⟩ :=
    rescaled_window_and_curv_on_component g0 hfin hpp hQ C
  intro k m _ _
  let T_term : ℝ := ((k + 1 : ℕ) : ℝ)
  let θ : ℝ := 4 * ((k + 1 : ℕ) : ℝ) + 2
  have hθ : 0 < θ := by positivity
  let r_ball : ℝ := 1
  let B0 : ℝ :=
    shiLocalUniformBound (Module.finrank ℝ E3) m (2 * (θ / 4))
      ((r_ball / (4 * Real.exp ((Module.finrank ℝ E3 : ℝ) ^ 2 * 2 * θ))) *
        Real.sqrt 2 /
          (4 * Real.exp ((Module.finrank ℝ E3 : ℝ) ^ 2 * 2 * (θ / 4)))) *
        2 / Real.sqrt (θ / 4) ^ m
  refine ⟨max B0 0, le_max_right _ _, ?_⟩
  have hAlim := hpp.1.2.2.2.2.2.2.2.1
  have hev_win := hι.tendsto_atTop.eventually (hwin (3 * k + 5))
  have hev_A := (hAlim.comp hι.tendsto_atTop).eventually_ge_atTop
    (2 * ((3 * k + 5 + 2 : ℕ) : ℝ) + 1)
  filter_upwards [hev_win, hev_A] with i hi hAi s hs x
  dsimp only [Function.comp_apply] at hAi
  have hwi := hi (ht_mem (ι i))
  let S_i := parabolicSolution (compMaxFlowSol g0 hfin C)
    (t (ι i)) (Q (ι i)) (hQ (ι i)) (ht_mem (ι i))
  have hS_i : IsSolutionOn S_i := parabolicSolution_isSolutionOn _ hS_C _ (Q (ι i)) (hQ (ι i)) _
  have hwin_sub : Icc (T_term - θ / 1) T_term ⊆
      Icc (-((3 * k + 5 + 2 : ℕ) : ℝ)) ((3 * k + 5 + 2 : ℕ) : ℝ) := by
    intro u hu
    have hu1 : ((k + 1 : ℕ) : ℝ) - (4 * ((k + 1 : ℕ) : ℝ) + 2) / 1 ≤ u := hu.1
    have hu2 : u ≤ ((k + 1 : ℕ) : ℝ) := hu.2
    constructor <;> · push_cast at hu1 hu2 ⊢; linarith
  have hcar : Icc (T_term - θ / 1) T_term ⊆
      (parabolicInterval _ (t (ι i)) (Q (ι i)) (ht_mem (ι i))).carrier :=
    hwin_sub.trans hwi.1
  have hreg : Ioo (T_term - θ / 1) T_term ⊆
      (parabolicInterval _ (t (ι i)) (Q (ι i)) (ht_mem (ι i))).regular :=
    fun _ hu => hwi.2.1 (hwin_sub ⟨hu.1.le, hu.2.le⟩)
  have hcurv : ∀ u ∈ Icc (T_term - θ / 1) T_term,
      ∀ y ∈ riemannianClosedBallOf (S_i.base.metric T_term) x (r_ball / Real.sqrt 1),
        curvDerivNormSq 0 (S_i.base.metric u) y ≤ (2 * 1) ^ 2 := by
    intro u hu y _
    have hu' := hwin_sub hu
    have hrm := hwi.2.2 u hu' y
    rw [← hmetric_eq (ι i) (ht_mem (ι i)) u] at hrm
    have hu_hi : u ≤ ((3 * k + 5 + 2 : ℕ) : ℝ) := hu'.2
    have hAu : A (ι i) / (A (ι i) - u) ≤ 2 := by
      have hpos : 0 < A (ι i) - u := by linarith
      rw [div_le_iff₀ hpos]
      linarith
    have hnn : 0 ≤ curvDerivNorm 0 (S_i.base.metric u) y := Real.sqrt_nonneg _
    have hle2 : curvDerivNorm 0 (S_i.base.metric u) y ≤ 2 := hrm.trans hAu
    have hsq : curvDerivNormSq 0 (S_i.base.metric u) y =
        (curvDerivNorm 0 (S_i.base.metric u) y) ^ 2 := by
      rw [curvDerivNorm, Real.sq_sqrt]
      exact Tensor0SBundle.normSq0S_nonneg _ _ _ _
    rw [hsq]
    nlinarith
  have hshi := (shi_curvDerivNorm_parabolicClosedWindow_on_terminal_ball S_i hS_i
    (T := T_term) (Q := 1) (θ := θ) (K := 2) (r := r_ball) one_pos hθ (by norm_num)
    one_pos hcar hreg x
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
    hcurv).2.2.2
  have hs_shift : s - T_term ∈ Icc (-(θ / 2)) 0 := by
    have hs1 : -((k + 1 : ℕ) : ℝ) ≤ s := hs.1
    have hs2 : s ≤ ((k + 1 : ℕ) : ℝ) := hs.2
    change s - ((k + 1 : ℕ) : ℝ) ∈ Icc (-((4 * ((k + 1 : ℕ) : ℝ) + 2) / 2)) 0
    constructor <;> linarith
  have hx_ball : x ∈ riemannianClosedBallOf
      ((S_i.parabolicClosedWindow T_term 1 θ one_pos hθ.le).base.metric 0) x (r_ball / 4) := by
    change riemannianEDistOf _ x x ≤ ENNReal.ofReal (r_ball / 4)
    rw [riemannianEDistOf_self]
    exact zero_le
  have hres := hshi m (s - T_term) hs_shift x hx_ball
  have hpeq :
      (S_i.parabolicClosedWindow T_term 1 θ one_pos hθ.le).base.metric (s - T_term) =
        S_i.base.metric s := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [SolutionOn.parabolicClosedWindow_metric]
    simp only [scaleMetric_one, div_one, add_sub_cancel]
  rw [hpeq, hmetric_eq (ι i) (ht_mem (ι i)) s] at hres
  exact hres.trans (le_max_left B0 0)

end ComponentFlow

section EternalExtractionOnComponent

private theorem restrictOpen_inner_val
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I3 M) (U : TopologicalSpace.Opens M)
    (x : M) (hx : x ∈ U) (v w : TangentSpace I3 x) :
    (g.restrictOpen U).inner ⟨x, hx⟩ v w = g.inner x v w := rfl

private theorem metricComparisonOn_comp_subtypeVal
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] [T2Space M]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N] [T2Space N]
    [SigmaCompactSpace N]
    (C : TopologicalSpace.Opens M) (hC : Nonempty C)
    {h : ℝ → SmoothRiemannianMetric I3 N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : PartialDiffeomorph I3 I3 N C ∞} {K : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (hK : K ⊆ F.source)
    (Cm : MetricComparisonOn h (fun s => (g s).restrictOpen C) F K times order eps) :
    Nonempty (MetricComparisonOn h g (F.trans (subtypeVal C hC)) K times order eps) := by
  let sub := subtypeVal (I := I3) C hC
  have hFsub : ∀ y ∈ K, MDifferentiableAt I3 I3 (F : N → C) y := fun y hy =>
    (F.contMDiffOn_toFun.mdifferentiableOn (by decide) y (hK hy)).mdifferentiableAt
      (F.open_source.mem_nhds (hK hy))
  have hsub_diff : ∀ z : C, MDifferentiableAt I3 I3 (Subtype.val : C → M) z := fun z =>
    (contMDiff_subtype_val (I := I3) (U := C) (n := (∞ : ℕ∞ω))).mdifferentiable (by decide) z
  refine ⟨{ pullback := Cm.pullback
            pullback_eq := fun s y hy v => by
              have heq_fn : (↑(F.trans sub).toPartialEquiv : N → M) =
                  (Subtype.val : C → M) ∘ (F : N → C) := rfl
              rw [Cm.pullback_eq s y hy v, heq_fn]
              have hcomp := mfderiv_comp (I := I3) (I' := I3) (I'' := I3)
                y (hsub_diff (F y)) (hFsub y hy)
              simp only [Function.comp_apply, hcomp, ContinuousLinearMap.comp_apply,
                mfderiv_subtype_val_apply, SmoothRiemannianMetric.restrictOpen_inner]
            jet := Cm.jet
            jet_zero := Cm.jet_zero
            jet_succ := Cm.jet_succ
            equivalence := Cm.equivalence
            close := Cm.close }⟩

private def componentSeq
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M)) :
    PointedRiemannianSeq.{u, 0, 0} I3 := {
  obj := fun i => {
    M := C
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := ⟨p (ι i), hp_mem i⟩
    metric := (critMetric (M := M) g0 t Q hQ (ι i) 0).restrictOpen C } }

private def compLocalW
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M)) :
    ∀ (_ : ℕ) (i : ℕ), TopologicalSpace.Opens
      ((componentSeq t Q hQ g0 C ι p hp_mem).obj i).M :=
  fun _ _ => (⊤ : TopologicalSpace.Opens C)

private def compLocalH
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M)) :
    ∀ (k i : ℕ), ℝ → SmoothRiemannianMetric I3
      (compLocalW t Q hQ g0 C ι p hp_mem k i) :=
  fun _ i s => ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C).restrictOpen ⊤

private theorem compLocalH_inner
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M))
    (k i : ℕ) (s : ℝ) (x : compLocalW t Q hQ g0 C ι p hp_mem k i) (v w : TangentSpace I3 x) :
    (compLocalH t Q hQ g0 C ι p hp_mem k i s).inner x v w =
      ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C).inner x.1 v w := by
  let U : TopologicalSpace.Opens C := ⊤
  let xc : C := x.1
  let xu : U := ⟨xc, trivial⟩
  exact SmoothRiemannianMetric.restrictOpen_inner
    ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) U xu v w

private theorem compLocalH_curvDerivNorm
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M))
    (k i m : ℕ) (s : ℝ) (x : compLocalW t Q hQ g0 C ι p hp_mem k i) :
    curvDerivNorm (I := I3) m (compLocalH t Q hQ g0 C ι p hp_mem k i s) x =
      curvDerivNorm (I := I3) m
        ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x.1 := by
  let U : TopologicalSpace.Opens C := ⊤
  let xu : U := ⟨x.1, trivial⟩
  exact curvDerivNorm_restrictOpen (I := I3) (k := m)
    ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) U xu

private theorem compLocalH_curvDerivNormSq
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M))
    (k i m : ℕ) (s : ℝ) (x : compLocalW t Q hQ g0 C ι p hp_mem k i) :
    curvDerivNormSq (I := I3) m (compLocalH t Q hQ g0 C ι p hp_mem k i s) x =
      curvDerivNormSq (I := I3) m
        ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x.1 := by
  let U : TopologicalSpace.Opens C := ⊤
  let xu : U := ⟨x.1, trivial⟩
  exact curvDerivNormSq_restrictOpen (I := I3)
    ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) U m xu

private theorem compLocalH_metricScalarAt
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M))
    (k i : ℕ) (s : ℝ) (x : compLocalW t Q hQ g0 C ι p hp_mem k i) :
    metricScalarAt (compLocalH t Q hQ g0 C ι p hp_mem k i s) x =
      metricScalarAt ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x.1 := by
  let U : TopologicalSpace.Opens C := ⊤
  let xu : U := ⟨x.1, trivial⟩
  exact metricScalarAt_restrictOpen
    ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) U xu

private theorem compLocalH_lowerBoundAt
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M))
    (k i : ℕ) (s : ℝ) (x : compLocalW t Q hQ g0 C ι p hp_mem k i) (c : ℝ) :
    curvatureOperatorLowerBoundAt ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C)
      x.1 (metricAlgebraicCurvatureTensorAt
        ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x.1) c →
    curvatureOperatorLowerBoundAt (compLocalH t Q hQ g0 C ι p hp_mem k i s) x
      (metricAlgebraicCurvatureTensorAt (compLocalH t Q hQ g0 C ι p hp_mem k i s) x) c := by
  let U : TopologicalSpace.Opens C := ⊤
  let xu : U := ⟨x.1, trivial⟩
  have hiff : curvatureOperatorLowerBoundAt
      (((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C).restrictOpen U) xu
      (metricAlgebraicCurvatureTensorAt
        (((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C).restrictOpen U) xu) c ↔
      curvatureOperatorLowerBoundAt ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C)
        x.1 (metricAlgebraicCurvatureTensorAt
          ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x.1) c := by
    rw [← localPullMetric_subtype_val]
    exact curvatureOperatorLowerBoundAt_localPullMetric_iff _ _ _ xu c
  exact hiff.mpr

private theorem compLocalH_edist
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M))
    (k i : ℕ) (s : ℝ) (z : compLocalW t Q hQ g0 C ι p hp_mem k i) (w : C) :
    riemannianEDistOf (I := I3) (compLocalH t Q hQ g0 C ι p hp_mem k i s) z ⟨w, trivial⟩ =
      riemannianEDistOf (I := I3)
        ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) z.1 w := by
  let U : TopologicalSpace.Opens C := ⊤
  let zu : U := ⟨z.1, trivial⟩
  let wu : U := ⟨w, trivial⟩
  exact riemannianEDistOf_restrictOpen_of_isClosed
    ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) U isClosed_univ zu wu

private theorem compLocalH_volume_ball
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M))
    (k i : ℕ) (s : ℝ) (z : compLocalW t Q hQ g0 C ι p hp_mem k i) (r : ℝ) :
    letI : SigmaCompactSpace (compLocalW t Q hQ g0 C ι p hp_mem k i) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3
          (compLocalW t Q hQ g0 C ι p hp_mem k i).isOpen)
    riemannianVolumeMeasure I3 (compLocalW t Q hQ g0 C ι p hp_mem k i)
        (compLocalH t Q hQ g0 C ι p hp_mem k i s)
        (riemannianBallOf (compLocalH t Q hQ g0 C ι p hp_mem k i s) z r) =
      riemannianVolumeMeasure I3 C ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C)
        (riemannianBallOf ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) z.1 r) := by
  let U : TopologicalSpace.Opens C := ⊤
  let _ : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)
  let zu : U := ⟨z.1, trivial⟩
  exact Integral.Measure.riemannianVolumeMeasure_ball_restrictOpen_of_isClosed (I := I3)
    ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) U isClosed_univ zu r

private theorem mfderiv_compLocalW_eq
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (t Q : ℕ → ℝ) (hQ : ∀ j, 0 < Q j) (g0 : SmoothRiemannianMetric I3 M)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (p : ℕ → M) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M))
    {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (V : TopologicalSpace.Opens N) (k i : ℕ)
    (φ : V → compLocalW t Q hQ g0 C ι p hp_mem k i)
    (hφ : IsLocalDiffeomorph I3 I3 ∞ φ)
    (F : PartialDiffeomorph I3 I3 N ((componentSeq t Q hQ g0 C ι p hp_mem).obj i).M ∞)
    (hVF : (V : Set N) ⊆ F.source)
    (hφF : ∀ z : V, (φ z : ((componentSeq t Q hQ g0 C ι p hp_mem).obj i).M) = F z)
    (x : V) (u : TangentSpace I3 x) :
    mfderiv I3 I3 φ x u = mfderiv I3 I3 F (x : N) u := by
  let objM := ((componentSeq t Q hQ g0 C ι p hp_mem).obj i).M
  let W_ki := compLocalW t Q hQ g0 C ι p hp_mem k i
  have hsub_W : MDifferentiableAt I3 I3 (Subtype.val : W_ki → objM) (φ x) :=
    (contMDiff_subtype_val (I := I3) (U := W_ki) (n := (∞ : ℕ∞ω))).mdifferentiable
      (by decide) (φ x)
  have hcomp := mfderiv_comp (I := I3) (I' := I3) (I'' := I3) x hsub_W
    ((hφ x).contMDiffAt.mdifferentiableAt (by decide))
  have heqf : (Subtype.val : W_ki → objM) ∘ φ = (F : N → objM) ∘ Subtype.val := funext hφF
  have hF_diff : MDifferentiableAt I3 I3 (F : N → objM) (x : N) :=
    ((F.contMDiffOn_toFun.mdifferentiableOn (by decide) (x : N)
      (hVF x.property)).mdifferentiableAt (F.open_source.mem_nhds (hVF x.property)))
  have hsub_V : MDifferentiableAt I3 I3 (Subtype.val : V → N) x :=
    (contMDiff_subtype_val (I := I3) (U := V) (n := (∞ : ℕ∞ω))).mdifferentiable (by decide) x
  have hmf_F := mfderiv_comp (I := I3) (I' := I3) (I'' := I3) x hF_diff hsub_V
  have hderiv : (mfderiv I3 I3 ((Subtype.val : W_ki → objM) ∘ φ) x u : E3) =
      (mfderiv I3 I3 ((F : N → objM) ∘ Subtype.val) x u : E3) := by
    have hcast : ∀ (q : V → objM) (hq : q = (F : N → objM) ∘ Subtype.val),
        (mfderiv I3 I3 q x u : E3) =
          (mfderiv I3 I3 ((F : N → objM) ∘ Subtype.val) x u : E3) := by
      rintro q rfl
      rfl
    exact hcast _ heqf
  have h1 := DFunLike.congr_fun hcomp u
  have h2 := DFunLike.congr_fun hmf_F u
  simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply] at h1 h2
  exact h1.symm.trans (hderiv.trans h2)

private structure AncientExtractionPack
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    (Tj : ℕ → ℝ) (p : ℕ → M) (t Q A : ℕ → ℝ)
    (hQ : ∀ j, 0 < Q j)
    (C : TopologicalSpace.Opens M) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M)) where
  κ₀ : ℝ
  hκ₀_pos : 0 < κ₀
  f : ℕ → ℕ
  hf : StrictMono f
  P : PointedRiemannianManifold.{u, 0, 0} I3
  F : PointedRiemannianConvergenceMaps (componentSeq t Q hQ g0 C ι p hp_mem) P f
  hPc : MetricComplete P
  hPconn : ConnectedSpace P.M
  V : ℕ → TopologicalSpace.Opens P.M
  N : ℕ → ℕ
  hV : ∀ k : ℕ, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)
  hVF : ∀ k j : ℕ, N k ≤ j → (V k : Set P.M) ⊆ F.source j
  φ : ∀ k j, N k ≤ j → V k → compLocalW t Q hQ g0 C ι p hp_mem k (f j)
  hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I3 I3 ∞ (φ k j hj)
  hφF : ∀ k j (hj : N k ≤ j) (z : V k),
    (φ k j hj z : ((componentSeq t Q hQ g0 C ι p hp_mem).obj (f j)).M) = F.map j z
  G_anc : ℝ → SmoothRiemannianMetric I3 P.M
  hG_anc0 : G_anc 0 = P.metric
  hG_anc_sol : IsSolutionOn ({ base.metric := G_anc } :
    SolutionOn (I := I3) (M := P.M) ancientTimeInterval)
  ψ : ℕ → ℕ
  hψ : StrictMono ψ
  hconv_anc : ∀ k (K : Set (V k)), IsCompact K → ∀ q : ℕ, ∀ η : ℝ, 0 < η →
    ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
      metricDerivNormSupOn K q
        (localPullMetric (compLocalH t Q hQ g0 C ι p hp_mem k (f (ψ i)) s)
          (φ k (ψ i) hi) (hφ k (ψ i) hi))
        ((G_anc s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η
  hcone_anc : ∀ s ≤ 0, ∀ x : P.M,
    metricAlgebraicCurvatureTensorAt (G_anc s) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I3)
  hcomplete_anc : ∀ s ≤ 0, RiemannianMetricComplete (I := I3) (G_anc s)
  hpara_anc : ∀ ρ : ℝ, 0 < ρ →
    ParabolicallyKappaNoncollapsedBelowScale ({ base.metric := G_anc } :
      SolutionOn (I := I3) (M := P.M) ancientTimeInterval) (κ₀ / 250) ρ

private theorem extract_ancient_on_component
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax (M := M) g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j)
    (C : TopologicalSpace.Opens M) (hC_closed : IsClosed (C : Set M))
    (hC_conn : IsConnected (C : Set M)) [SigmaCompactSpace C]
    (ι : ℕ → ℕ) (hι : StrictMono ι) (hp_mem : ∀ i, p (ι i) ∈ (C : Set M)) :
    Nonempty (AncientExtractionPack g0 hfin Tj p t Q A hQ C ι hp_mem) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_closed.isCompact
  have : ConnectedSpace C := Subtype.connectedSpace hC_conn
  obtain ⟨hTj, hTjlim, ht_bounds, hQdef, hAdef, hQnn, hQlim, hAlim, htlim,
    hQtlim, hbound⟩ := hpp.1
  have hQlim_ι : Tendsto (fun i => Q (ι i)) atTop atTop := hQlim.comp hι.tendsto_atTop
  have hAlim_ι : Tendsto (fun i => A (ι i)) atTop atTop := hAlim.comp hι.tendsto_atTop
  have ⟨hS_C, ht_mem, hmetric_eq, hwin⟩ :=
    rescaled_window_and_curv_on_component g0 hfin hpp hQ C
  have hshi_C := shi_derivatives_on_component_subseq g0 hfin hpp hQ C hC_closed ι hι
  let T : ℝ := (maximalTime g0).toReal
  let hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
  let S_C := compMaxFlowSol g0 hfin C
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  obtain ⟨κ₀, hκ₀_pos, hsp_nc⟩ :=
    spatialNoLocalCollapsing_three (I := I3) (M := C) hT S_C hS_C hdim one_pos
  have hpara_C := parabolicallyKappaNoncollapsedBelowScale_of_spatially hsp_nc
  let S_parab (i : ℕ) :=
    parabolicSolution S_C (t (ι i)) (Q (ι i)) (hQ (ι i)) (ht_mem (ι i))
  have hS_parab (i : ℕ) : IsSolutionOn (S_parab i) :=
    parabolicSolution_isSolutionOn _ hS_C _ (Q (ι i)) (hQ (ι i)) _
  have hpara_seq (i : ℕ) : ParabolicallyKappaNoncollapsedBelowScale (S_parab i) κ₀
      (Real.sqrt (Q (ι i))) := by
    simpa only [mul_one] using parabolicallyKappaNoncollapsedBelowScale_parabolicSolution
      S_C (t (ι i)) (Q (ι i)) (hQ (ι i)) (ht_mem (ι i)) κ₀ 1 hpara_C
  let X_C := componentSeq t Q hQ g0 C ι p hp_mem
  let W := compLocalW t Q hQ g0 C ι p hp_mem
  let h := compLocalH t Q hQ g0 C ι p hp_mem
  have hcompact : ∀ R : ℝ, 0 < R →
      ∀ᶠ i in atTop, IsCompact (riemannianClosedBallOf (X_C.obj i).metric
        (X_C.obj i).basepoint R) := fun R _ => Eventually.of_forall fun i => by
    have : CompactSpace (X_C.obj i).M := ‹CompactSpace C›
    exact (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ K_curv : ℝ, 0 ≤ K_curv →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * K_curv ^ 2 ≤ 1 ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (X_C.obj i).metric
        (X_C.obj i).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E3) ≤
          riemannianVolumeMeasure I3 (X_C.obj i).M (X_C.obj i).metric
            (riemannianBallOf (X_C.obj i).metric x a) := by
    intro r R hr hrR K_curv hK_nn
    let a : ℝ := min ((R - r) / 2) (min (1 / (K_curv + 1)) (1 / 2))
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have ha_R : r + a ≤ R := by
      have h1 : a ≤ (R - r) / 2 := min_le_left _ _
      linarith
    have ha_half : a ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have ha_K : a * K_curv ≤ 1 := by
      have h1 : a ≤ 1 / (K_curv + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hK_nn
      calc a * K_curv ≤ (1 / (K_curv + 1)) * K_curv := h2
        _ = K_curv / (K_curv + 1) := by ring
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have ha_curv : a ^ 4 * K_curv ^ 2 ≤ 1 := by
      have h1 : (a * K_curv) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ha_K
      have h2 : a ^ 2 ≤ 1 := pow_le_one₀ ha_pos.le (by linarith)
      calc a ^ 4 * K_curv ^ 2 = a ^ 2 * (a * K_curv) ^ 2 := by ring
        _ ≤ 1 * 1 := mul_le_mul h2 h1 (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨a, κ₀, ha_pos, hκ₀_pos, ha_R, ha_curv, ?_⟩
    have hev_win0 := hι.tendsto_atTop.eventually (hwin 0)
    have hev_Q := (Real.tendsto_sqrt_atTop.comp hQlim_ι).eventually_ge_atTop a
    have hev_A := hAlim_ι.eventually_gt_atTop 0
    filter_upwards [hev_win0, hev_Q, hev_A] with i hi hQa hAi x _
    have hwi := hi (ht_mem (ι i))
    have hzero_car : (0 : ℝ) ∈ (parabolicInterval _ (t (ι i)) (Q (ι i))
        (ht_mem (ι i))).carrier :=
      hwi.1 ⟨by norm_num, by norm_num⟩
    let B_x : FlowMetricBall (S_parab i) ⟨0, hzero_car⟩ := ⟨x, a, ha_pos⟩
    have hctrl : B_x.IsParabolicallyRmControlled := by
      refine ⟨fun s hs => hwi.1 ⟨?_, ?_⟩, fun s hs y _ => ?_⟩
      · have hs2 : s ≤ 0 := hs.2
        have ha2 : a ^ 2 ≤ 1 := by nlinarith
        have hlo := hs.1
        change (0 : ℝ) - a ^ 2 ≤ s at hlo
        push_cast; linarith
      · have hs2 : s ≤ 0 := hs.2
        push_cast; linarith
      · have hs2 : s ≤ 0 := hs.2
        have hs' : s ∈ Icc (-((0 + 2 : ℕ) : ℝ)) ((0 + 2 : ℕ) : ℝ) := by
          have : a ^ 2 ≤ 1 := by nlinarith
          have hlo := hs.1
          change (0 : ℝ) - a ^ 2 ≤ s at hlo
          constructor <;> · push_cast at *; linarith
        have hrm := hwi.2.2 s hs' y
        rw [← hmetric_eq (ι i) (ht_mem (ι i)) s] at hrm
        have hAs : A (ι i) / (A (ι i) - s) ≤ 1 := by
          have hpos : 0 < A (ι i) - s := by linarith
          exact (div_le_one hpos).mpr (by linarith)
        have hle1 : curvDerivNorm 0 ((S_parab i).base.metric s) y ≤ 1 := hrm.trans hAs
        have hnsq : FlowMetricBall.rmNormSq (S_parab i) s y =
            (curvDerivNorm 0 ((S_parab i).base.metric s) y) ^ 2 := by
          change Tensor0SBundle.normSq0S ((S_parab i).base.metric s) y 4
              (metricRm04 ((S_parab i).base.metric s) y) =
            (Real.sqrt (Tensor0SBundle.normSq0S ((S_parab i).base.metric s) y 4
              (metricRm04 ((S_parab i).base.metric s) y))) ^ 2
          exact (Real.sq_sqrt (Tensor0SBundle.normSq0S_nonneg _ _ _ _)).symm
        change a ^ 4 * FlowMetricBall.rmNormSq (S_parab i) s y ≤ 1
        rw [hnsq]
        have hsq1 : (curvDerivNorm 0 ((S_parab i).base.metric s) y) ^ 2 ≤ 1 :=
          pow_le_one₀ (Real.sqrt_nonneg _) hle1
        have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ ha_pos.le (by linarith)
        calc a ^ 4 * (curvDerivNorm 0 ((S_parab i).base.metric s) y) ^ 2
            ≤ 1 * 1 := mul_le_mul ha4 hsq1 (sq_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hv := ((hpara_seq i).2 ⟨0, hzero_car⟩ B_x hQa hctrl).2
    rw [FlowMetricBall.volume_eq_riemannianVolumeMeasure] at hv
    rw [← ENNReal.ofReal_pow ha_pos.le, ← ENNReal.ofReal_mul hκ₀_pos.le] at hv
    dsimp only [X_C, componentSeq]
    rw [← hmetric_eq (ι i) (ht_mem (ι i)) 0]
    exact hv
  have hball : ∀ k : ℕ, ∀ᶠ i in atTop,
      riemannianClosedBallOf (X_C.obj i).metric (X_C.obj i).basepoint ((k + 1 : ℕ) : ℝ) ⊆
        (W k i : Set (X_C.obj i).M) := fun _ => Eventually.of_forall fun _ _ _ => trivial
  have hsol : ∀ k : ℕ, ∀ᶠ i in atTop,
      IsSolutionOn ({ base.metric := h k i } : SolutionOn (I := I3) (M := W k i)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
          (neg_nonpos.mpr (Nat.cast_nonneg _)))) := by
    intro k
    filter_upwards [hι.tendsto_atTop.eventually (hwin k)] with i hi
    have hwi := hi (ht_mem (ι i))
    have hslab : Icc (-((k + 2 : ℕ) : ℝ)) 0 ⊆
        (parabolicInterval _ (t (ι i)) (Q (ι i)) (ht_mem (ι i))).carrier :=
      fun s hs => hwi.1 ⟨hs.1, hs.2.trans (Nat.cast_nonneg _)⟩
    have hreg : Ioo (-((k + 2 : ℕ) : ℝ)) 0 ⊆
        (parabolicInterval _ (t (ι i)) (Q (ι i)) (ht_mem (ι i))).regular :=
      fun s hs => hwi.2.1 ⟨hs.1.le, hs.2.le.trans (Nat.cast_nonneg _)⟩
    let D_loc : RealTimeInterval :=
      RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))
    let U_top : TopologicalSpace.Opens C := ⊤
    have : SigmaCompactSpace U_top :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 U_top.isOpen)
    have hS_loc := isSolutionOn_restrictOpen _
      (isSolutionOn_timeRestrict (D' := D_loc) (hS_parab i) hslab hreg) U_top
    have hS_top : IsSolutionOn ({ base.metric := fun s =>
        ((critMetric g0 t Q hQ (ι i) s).restrictOpen C).restrictOpen U_top } :
          SolutionOn (I := I3) (M := U_top) D_loc) :=
      hS_loc.congr_metric fun s _ => by
        change ((S_parab i).base.metric s).restrictOpen U_top =
          ((critMetric g0 t Q hQ (ι i) s).restrictOpen C).restrictOpen U_top
        rw [hmetric_eq (ι i) (ht_mem (ι i)) s]
    exact hS_top
  have hzero : ∀ k : ℕ, ∀ᶠ i in atTop,
      h k i 0 = (X_C.obj i).metric.restrictOpen (W k i) := fun _ =>
    Eventually.of_forall fun _ => by
      dsimp only [h, compLocalH, X_C, componentSeq, W, compLocalW]
      rfl
  have hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      ∀ u ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k i,
        (x : (X_C.obj i).M) ∈ riemannianClosedBallOf (X_C.obj i).metric
          (X_C.obj i).basepoint ((k + 1 : ℕ) : ℝ) →
        curvDerivNorm (I := I3) m (h k i u) x ≤ B := by
    intro k m
    obtain ⟨B, hB, hb⟩ := hshi_C k m 1 one_pos
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb] with i hi u hu x _
    have hu' : u ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) :=
      ⟨hu.1, hu.2.trans (Nat.cast_nonneg _)⟩
    rw [compLocalH_curvDerivNorm]
    exact hi u hu' x.1
  have hcompat : ∀ k l : ℕ, ∀ᶠ i in atTop,
      ∀ u ∈ Icc (-((min k l + 1 : ℕ) : ℝ)) 0,
        (h k i u).restrictOpenOfSubset (inf_le_left : W k i ⊓ W l i ≤ W k i) =
          (h l i u).restrictOpenOfSubset (inf_le_right : W k i ⊓ W l i ≤ W l i) :=
    fun _ _ => Eventually.of_forall fun _ _ _ => rfl
  obtain ⟨f, hf, P, F, ⟨C0, hC0⟩, hPc, hPconn, -, V, N, hV, hVF, φ, hφ, hφF,
      G_anc, hG_anc0, hG_anc_sol, ψ, hψ, hconv_anc⟩ :=
    exists_ancient_pointed_flow_limit_of_local_solutions (I := I3) (X := X_C)
      hcompact hvol W h hball hsol hzero hjets hcompat
  obtain ⟨Phi, hPhi, hpinch_C⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      hT S_C hS_C hdim
  have hpinch_W : ∀ k : ℕ, ∀ᶠ i in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k i,
      curvatureOperatorLowerBoundAt (h k i s) x (metricAlgebraicCurvatureTensorAt (h k i s) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (ι i)) Phi
          (metricScalarAt (h k i s) x)) := by
    intro k
    filter_upwards [hι.tendsto_atTop.eventually (hwin k)] with i hi s hs x
    have hwi := hi (ht_mem (ι i))
    have hscar : parabolicTime (t (ι i)) (Q (ι i)) s ∈ Ico 0 T := by
      have hs' : s ∈ Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) := by
        have h1 : -((k + 2 : ℕ) : ℝ) ≤ -((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact ⟨h1.trans hs.1, hs.2.trans (Nat.cast_nonneg _)⟩
      exact hwi.1 hs'
    have hp_para := phiAlmostNonnegative_paraSolution S_C (hQ (ι i)) (ht_mem (ι i))
      hpinch_C s hscar x.1
    have hp_para' : curvatureOperatorLowerBoundAt
        ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x.1
        (metricAlgebraicCurvatureTensorAt
          ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x.1)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (ι i)) Phi
          (metricScalarAt ((critMetric (M := M) g0 t Q hQ (ι i) s).restrictOpen C) x.1)) := by
      rw [← hmetric_eq (ι i) (ht_mem (ι i)) s]
      exact hp_para
    rw [compLocalH_metricScalarAt]
    exact compLocalH_lowerBoundAt t Q hQ g0 C ι p hp_mem k i s x _ hp_para'
  obtain ⟨hcone_anc, hcomplete_anc⟩ :=
    ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete
      hf hPc hPconn hV hG_anc0 hG_anc_sol hψ hconv_anc hQlim_ι hPhi hpinch_W
  have hpara_anc : ∀ ρ : ℝ, 0 < ρ →
      ParabolicallyKappaNoncollapsedBelowScale ({ base.metric := G_anc } :
        SolutionOn (I := I3) (M := P.M) ancientTimeInterval) (κ₀ / 250) ρ := by
    intro ρ hρ
    refine parabolicallyKappaNoncollapsedBelowScale_of_local_pinching_flow_limit
      hsol hκ₀_pos hQlim_ι one_pos ?_ hf F hPc hPconn hV hVF φ hφ hφF hG_anc0
      hG_anc_sol hψ hconv_anc hQlim_ι hPhi hpinch_W ρ hρ
    intro k
    filter_upwards [hι.tendsto_atTop.eventually (hwin k)] with i hi σ hσ z r hr hrQ hsub hcpt hrm
    have : SigmaCompactSpace (W k i) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (W k i).isOpen)
    have hwi := hi (ht_mem (ι i))
    have hσ_car : σ ∈ (parabolicInterval _ (t (ι i)) (Q (ι i)) (ht_mem (ι i))).carrier :=
      hwi.1 ⟨by push_cast at hσ ⊢; linarith [hσ.1], hσ.2.trans (Nat.cast_nonneg _)⟩
    let Bz : FlowMetricBall (S_parab i) ⟨σ, hσ_car⟩ := ⟨z.1, r, hr⟩
    have hctrl : Bz.IsParabolicallyRmControlled := by
      refine ⟨fun s hs => hwi.1 ⟨(hsub hs).1, (hsub hs).2.trans (Nat.cast_nonneg _)⟩,
        fun s hs w hw => ?_⟩
      change r ^ 4 * FlowMetricBall.rmNormSq (S_parab i) s w ≤ 1
      have hw_top : (⟨w, trivial⟩ : W k i) ∈ riemannianBallOf (h k i σ) z r := by
        change riemannianEDistOf (h k i σ) z ⟨w, trivial⟩ < ENNReal.ofReal r
        rw [compLocalH_edist, ← hmetric_eq (ι i) (ht_mem (ι i)) σ]
        exact hw
      have hrmw := hrm s hs ⟨w, trivial⟩ hw_top
      rw [compLocalH_curvDerivNormSq, ← hmetric_eq (ι i) (ht_mem (ι i)) s] at hrmw
      exact hrmw
    have hv := ((hpara_seq i).2 ⟨σ, hσ_car⟩ Bz (by linarith) hctrl).2
    rw [FlowMetricBall.volume_eq_riemannianVolumeMeasure] at hv
    rw [hdim, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hκ₀_pos.le] at hv
    rw [compLocalH_volume_ball, ← hmetric_eq (ι i) (ht_mem (ι i)) σ]
    exact hv
  exact ⟨{
    κ₀ := κ₀
    hκ₀_pos := hκ₀_pos
    f := f
    hf := hf
    P := P
    F := F
    hPc := hPc
    hPconn := hPconn
    V := V
    N := N
    hV := hV
    hVF := hVF
    φ := φ
    hφ := hφ
    hφF := hφF
    G_anc := G_anc
    hG_anc0 := hG_anc0
    hG_anc_sol := hG_anc_sol
    ψ := ψ
    hψ := hψ
    hconv_anc := hconv_anc
    hcone_anc := hcone_anc
    hcomplete_anc := hcomplete_anc
    hpara_anc := hpara_anc }⟩

private structure ForwardEternalData
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    {g0 : SmoothRiemannianMetric I3 M} {hfin : maximalTime g0 < ⊤}
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    {hQ : ∀ j, 0 < Q j}
    {C : TopologicalSpace.Opens M} [SigmaCompactSpace C]
    {ι : ℕ → ℕ} {hp_mem : ∀ i, p (ι i) ∈ (C : Set M)}
    (E0 : AncientExtractionPack g0 hfin Tj p t Q A hQ C ι hp_mem) where
  ρ : ℕ → ℕ
  hρ : StrictMono ρ
  M0 : ℕ → ℕ
  hM0N : ∀ k, E0.N k ≤ M0 k
  hM0_win : ∀ k, ∀ i ≥ M0 k,
    ∀ (htj : t (ι (E0.f (E0.ψ i))) ∈ (RealTimeInterval.closedOpen 0 (maximalTime g0).toReal
      (ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne)).carrier),
    Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆
      (parabolicInterval _ (t (ι (E0.f (E0.ψ i)))) (Q (ι (E0.f (E0.ψ i)))) htj).carrier ∧
    Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆
      (parabolicInterval _ (t (ι (E0.f (E0.ψ i)))) (Q (ι (E0.f (E0.ψ i)))) htj).regular
  G_eternal : ℝ → SmoothRiemannianMetric I3 E0.P.M
  hG_eternal_le0 : ∀ s : ℝ, s ≤ 0 → G_eternal s = E0.G_anc s
  hG_eternal_sol : IsSolutionOn ({ base.metric := G_eternal } :
    SolutionOn (I := I3) (M := E0.P.M) allTimeInterval)
  hcurv_eternal : ∀ s : ℝ, ∀ x : E0.P.M,
    Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (G_eternal s) x 4
      (metricRm04At (G_eternal s) x)) ≤ 1
  hcomplete_eternal : ∀ s : ℝ, RiemannianMetricComplete (I := I3) (G_eternal s)

private theorem extend_forward_and_glue_on_component
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    {g0 : SmoothRiemannianMetric I3 M} {hfin : maximalTime g0 < ⊤}
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax (M := M) g0 Tj p t Q A) {hQ : ∀ j, 0 < Q j}
    {C : TopologicalSpace.Opens M} (hC_closed : IsClosed (C : Set M))
    [SigmaCompactSpace C]
    {ι : ℕ → ℕ} (hι : StrictMono ι) {hp_mem : ∀ i, p (ι i) ∈ (C : Set M)}
    (E0 : AncientExtractionPack g0 hfin Tj p t Q A hQ C ι hp_mem) :
    Nonempty (ForwardEternalData E0) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_closed.isCompact
  have : ConnectedSpace E0.P.M := E0.hPconn
  have : PreconnectedSpace E0.P.M := E0.hPconn.toPreconnectedSpace
  have : ConnectedSpace E0.P.M := E0.hPconn
  have : PreconnectedSpace E0.P.M := E0.hPconn.toPreconnectedSpace
  have ⟨hS_C, ht_mem, hmetric_eq, hwin⟩ :=
    rescaled_window_and_curv_on_component g0 hfin hpp hQ C
  have hshi_C := shi_derivatives_on_component_subseq g0 hfin hpp hQ C hC_closed ι hι
  have hAlim_ι : Tendsto (fun i => A (ι i)) atTop atTop :=
    hpp.1.2.2.2.2.2.2.2.1.comp hι.tendsto_atTop
  let S_parab (i : ℕ) :=
    parabolicSolution (compMaxFlowSol g0 hfin C)
      (t (ι i)) (Q (ι i)) (hQ (ι i)) (ht_mem (ι i))
  have hS_parab (i : ℕ) : IsSolutionOn (S_parab i) :=
    parabolicSolution_isSolutionOn _ hS_C _ (Q (ι i)) (hQ (ι i)) _
  let D_fwd (k : ℕ) : RealTimeInterval :=
    RealTimeInterval.closed (-1) ((k + 1 : ℕ) : ℝ)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith)
  let D_wide (k : ℕ) : RealTimeInterval :=
    RealTimeInterval.closed (-2) ((k + 1 : ℕ) : ℝ)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith)
  have hM0_ex : ∀ k : ℕ, ∃ M0 : ℕ, E0.N k ≤ M0 ∧
      ∀ i ≥ M0,
        ∀ (htj : t (ι (E0.f (E0.ψ i))) ∈ (RealTimeInterval.closedOpen 0 (maximalTime g0).toReal
          (ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne)).carrier),
        Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆
          (parabolicInterval _ (t (ι (E0.f (E0.ψ i)))) (Q (ι (E0.f (E0.ψ i)))) htj).carrier ∧
        Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆
          (parabolicInterval _ (t (ι (E0.f (E0.ψ i)))) (Q (ι (E0.f (E0.ψ i)))) htj).regular := by
    intro k
    have hev := (E0.hf.tendsto_atTop.comp E0.hψ.tendsto_atTop).eventually
      (hι.tendsto_atTop.eventually (hwin k))
    obtain ⟨M1, hM1⟩ := eventually_atTop.mp hev
    refine ⟨max (E0.N k) M1, le_max_left _ _, fun i hi htj => ?_⟩
    have hwi := hM1 i ((le_max_right _ _).trans hi) htj
    exact ⟨hwi.1, hwi.2.1⟩
  choose M0 hM0N hM0_win using hM0_ex
  have hfwd_wide_ex : ∀ k m : ℕ, ∃ S' : SolutionOn (I := I3) (M := E0.V k) (D_wide k),
      IsSolutionOn S' ∧
      ∀ s (x : E0.V k) (v w : TangentSpace I3 x),
        (S'.base.metric s).inner x v w =
          ((S_parab (E0.f (E0.ψ (m + M0 k)))).base.metric s).inner
            (E0.F.partialDiffeomorph (E0.ψ (m + M0 k)) x)
            (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ (m + M0 k))) x v)
            (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ (m + M0 k))) x w) := by
    intro k m
    have hi_ge : E0.N k ≤ E0.ψ (m + M0 k) :=
      (hM0N k).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))
    have hslab : (D_wide k).carrier ⊆
        (parabolicInterval _ (t (ι (E0.f (E0.ψ (m + M0 k)))))
          (Q (ι (E0.f (E0.ψ (m + M0 k))))) (ht_mem _)).carrier :=
      fun s hs => (hM0_win k (m + M0 k) (Nat.le_add_left _ _) _).1
        ⟨(by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith :
          -((k + 2 : ℕ) : ℝ) ≤ -2).trans hs.1, hs.2.trans (by push_cast; linarith)⟩
    have hreg : (D_wide k).regular ⊆
        (parabolicInterval _ (t (ι (E0.f (E0.ψ (m + M0 k)))))
          (Q (ι (E0.f (E0.ψ (m + M0 k))))) (ht_mem _)).regular :=
      fun s hs => (hM0_win k (m + M0 k) (Nat.le_add_left _ _) _).2
        ⟨(by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith :
          -((k + 2 : ℕ) : ℝ) ≤ -2).trans hs.1.le, hs.2.le.trans (by push_cast; linarith)⟩
    have hS_res := isSolutionOn_timeRestrict (hS_parab (E0.f (E0.ψ (m + M0 k)))) hslab hreg
    have : SigmaCompactSpace (E0.V k) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (E0.V k).isOpen)
    exact Perelman.KappaSolutions.exists_local_solution_of_partialDiffeomorph
      _ hS_res (E0.F.partialDiffeomorph (E0.ψ (m + M0 k))) (E0.V k)
      (E0.hVF k (E0.ψ (m + M0 k)) hi_ge)
  choose L_fwd_wide hL_fwd_wide hL_fwd_inner using hfwd_wide_ex
  let L_fwd (k m : ℕ) : SolutionOn (I := I3) (M := E0.V k) (D_fwd k) :=
    { base.metric := (L_fwd_wide k m).base.metric }
  have hL_fwd (k m : ℕ) : IsSolutionOn (L_fwd k m) :=
    isSolutionOn_timeRestrict (hL_fwd_wide k m)
      (fun _ hs => ⟨(by norm_num : (-2 : ℝ) ≤ -1).trans hs.1, hs.2⟩)
      (fun _ hs => ⟨(by norm_num : (-2 : ℝ) < -1).trans hs.1, hs.2⟩)
  let h := compLocalH t Q hQ g0 C ι p hp_mem
  have hL_fwd_eq : ∀ k m (hi : E0.N k ≤ E0.ψ (m + M0 k)) (s : ℝ),
      (L_fwd k m).base.metric s =
        localPullMetric (h k (E0.f (E0.ψ (m + M0 k))) s)
          (E0.φ k (E0.ψ (m + M0 k)) hi) (E0.hφ k (E0.ψ (m + M0 k)) hi) := by
    intro k m hi s
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hL_fwd_inner k m s x v w, localPullMetric_inner, compLocalH_inner,
      ← hmetric_eq (ι (E0.f (E0.ψ (m + M0 k)))) (ht_mem _) s]
    have hφ_eq : ((E0.φ k (E0.ψ (m + M0 k)) hi x).1 : C) =
        E0.F.partialDiffeomorph (E0.ψ (m + M0 k)) x := E0.hφF k (E0.ψ (m + M0 k)) hi x
    have hmf := mfderiv_compLocalW_eq t Q hQ g0 C ι p hp_mem (E0.V k) k
      (E0.f (E0.ψ (m + M0 k))) (E0.φ k (E0.ψ (m + M0 k)) hi) (E0.hφ k (E0.ψ (m + M0 k)) hi)
      (E0.F.partialDiffeomorph (E0.ψ (m + M0 k))) (E0.hVF k (E0.ψ (m + M0 k)) hi)
      (E0.hφF k (E0.ψ (m + M0 k)) hi) x
    rw [hφ_eq, hmf v, hmf w]
  have hab : ∀ k : ℕ, (-1 : ℝ) < ((k + 1 : ℕ) : ℝ) := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith
  have hslab_fwd : ∀ k : ℕ, Icc (-1 : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ (D_fwd k).carrier := fun _ _ hs => hs
  have hreg_fwd : ∀ k : ℕ, Ioo (-1 : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ (D_fwd k).regular := fun _ _ hs => hs
  have hgram_fwd : ∀ k m (x : E0.V k) (i j : Fin (Module.finrank ℝ E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × E0.V k => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          ((L_fwd k m).base.metric q.1) x q.2 i j)
        (Icc (-1) ((k + 1 : ℕ) : ℝ) ×ˢ (trivializationAt E3 (TangentSpace I3) x).baseSet) := by
    intro k m x i j
    have : SigmaCompactSpace (E0.V k) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (E0.V k).isOpen)
    have hcl := solution_metricCLMSection_contMDiffOn_closed (L_fwd_wide k m) (hL_fwd_wide k m)
      (by norm_num : (-2 : ℝ) < -1) (hab k) (fun _ hh => hh) (fun _ hh => hh)
    exact chartGramMatrix_joint_contMDiffOn (L_fwd_wide k m).base.metric
      (Icc (-1) ((k + 1 : ℕ) : ℝ)) hcl x i j
  have hinitial_fwd : ∀ k : ℕ, MetricCInfConvergenceOnCompacts
      (fun m => (L_fwd k m).base.metric (-1))
      ((E0.G_anc (-1)).restrictOpen (E0.V k)) ((E0.G_anc (-1)).restrictOpen (E0.V k)) := by
    intro k
    have hconv_ref : MetricCInfConvergenceOnCompacts
        (fun m => (L_fwd k m).base.metric (-1))
        ((E0.G_anc (-1)).restrictOpen (E0.V k)) (E0.P.metric.restrictOpen (E0.V k)) := by
      intro K hK q ε hε
      obtain ⟨j0, hj0⟩ := E0.hconv_anc k K hK q ε hε
      refine ⟨j0, fun m hm => ?_⟩
      obtain ⟨hi_n, hmt⟩ := hj0 (m + M0 k) (hm.trans (Nat.le_add_right m (M0 k)))
      have h0 := hmt (-1)
        ⟨by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith, by norm_num⟩
      dsimp only
      rwa [hL_fwd_eq k m hi_n (-1)]
    exact hconv_ref.change_reference ((E0.G_anc (-1)).restrictOpen (E0.V k))
  have hcurv_fwd : ∀ k, ∀ K : Set (E0.V k), IsCompact K → ∀ q : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m in atTop,
        ∀ s ∈ Icc (-1 : ℝ) ((k + 1 : ℕ) : ℝ), ∀ x ∈ K,
          curvDerivNorm q ((L_fwd k m).base.metric s) x ≤ B := by
    intro k K _ q
    obtain ⟨B, hB, hb⟩ := hshi_C k q 1 one_pos
    refine ⟨B, hB, ?_⟩
    have hev := ((E0.hf.tendsto_atTop.comp E0.hψ.tendsto_atTop).comp
      (tendsto_add_atTop_nat (M0 k))).eventually hb
    filter_upwards [hev] with m hm s hs x _
    have hs' : s ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) :=
      ⟨(by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith :
        -((k + 1 : ℕ) : ℝ) ≤ -1).trans hs.1, hs.2⟩
    have hi : E0.N k ≤ E0.ψ (m + M0 k) :=
      (hM0N k).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))
    rw [hL_fwd_eq k m hi s, curvDerivNorm_localPullMetric, compLocalH_curvDerivNorm]
    exact hm s hs' (E0.φ k (E0.ψ (m + M0 k)) hi x).1
  obtain ⟨ρ, hρ, hsol_cover⟩ :=
    exists_common_solution_subsequence_on_open_sets_of_initial_convergence
      E0.V D_fwd L_fwd hL_fwd (fun k => (E0.G_anc (-1)).restrictOpen (E0.V k)) (fun _ => -1)
      (fun k => ((k + 1 : ℕ) : ℝ)) hab hslab_fwd hreg_fwd hgram_fwd hinitial_fwd hcurv_fwd M0
  choose g_fwd hg_fwd0 hg_fwd_sol _ hg_fwd_conv using hsol_cover
  have hg_fwd_anc0 : ∀ n : ℕ, g_fwd n 0 = E0.P.metric.restrictOpen (E0.V n) := by
    intro n
    have : SigmaCompactSpace (E0.V n) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (E0.V n).isOpen)
    have hA : MetricCInfConvergenceOnCompacts
        (fun i => (L_fwd n (ρ i - M0 n)).base.metric 0)
        (g_fwd n 0) ((E0.G_anc (-1)).restrictOpen (E0.V n)) := by
      intro K hK q ε hε
      obtain ⟨j0, hj0⟩ := hg_fwd_conv n K hK q ε hε
      exact ⟨j0, fun i hi => hj0 i hi 0 ⟨by norm_num, Nat.cast_nonneg _⟩⟩
    have hB : MetricCInfConvergenceOnCompacts
        (fun i => (L_fwd n (ρ i - M0 n)).base.metric 0)
        (E0.P.metric.restrictOpen (E0.V n)) (E0.P.metric.restrictOpen (E0.V n)) := by
      intro K hK q ε hε
      obtain ⟨j0, hj0⟩ := E0.hconv_anc n K hK q ε hε
      obtain ⟨j1, hj1⟩ := eventually_atTop.mp (hρ.tendsto_atTop.eventually_ge_atTop (max j0 (M0 n)))
      refine ⟨j1, fun i hi => ?_⟩
      have hrm : max j0 (M0 n) ≤ ρ i := hj1 i hi
      have hiM : M0 n ≤ ρ i := (le_max_right _ _).trans hrm
      obtain ⟨hi_n, hmt⟩ := hj0 (ρ i) ((le_max_left _ _).trans hrm)
      have h0 := hmt 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg _), le_rfl⟩
      rw [E0.hG_anc0] at h0
      have hsub : (ρ i - M0 n) + M0 n = ρ i := Nat.sub_add_cancel hiM
      have hi_le : E0.N n ≤ E0.ψ ((ρ i - M0 n) + M0 n) :=
        (hM0N n).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))
      have hcast_lp : ∀ a (ha : E0.N n ≤ E0.ψ a) (heq : a = ρ i),
          localPullMetric (h n (E0.f (E0.ψ a)) 0) (E0.φ n (E0.ψ a) ha) (E0.hφ n (E0.ψ a) ha) =
            localPullMetric (h n (E0.f (E0.ψ (ρ i))) 0)
              (E0.φ n (E0.ψ (ρ i)) hi_n) (E0.hφ n (E0.ψ (ρ i)) hi_n) := by
        rintro a ha rfl
        rfl
      dsimp only
      rw [hL_fwd_eq n (ρ i - M0 n) hi_le 0, hcast_lp _ hi_le hsub]
      exact h0
    exact metricCInf_unique _ _ _ _ _ hA hB
  have hcover : ∀ x : E0.P.M, ∃ k : ℕ, x ∈ E0.V k := by
    intro x
    have hne := riemannianEDistOf_ne_top E0.P.metric E0.P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf E0.P.metric E0.P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (E0.V k : Set E0.P.M)
    rw [E0.hV]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr ?_
    push_cast; linarith
  have hV_mono : Monotone E0.V := by
    intro k l hkl z hz
    change z ∈ (E0.V l : Set E0.P.M)
    have hz' : z ∈ (E0.V k : Set E0.P.M) := hz
    rw [E0.hV] at hz' ⊢
    refine riemannianBallOf_mono _ _ ?_ hz'
    have : ((k + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have hfwd_compat : ∀ n m : ℕ, ∀ s ∈ Icc (-1 : ℝ) ((min n m + 1 : ℕ) : ℝ),
      (g_fwd n s).restrictOpenOfSubset (inf_le_left : E0.V n ⊓ E0.V m ≤ E0.V n) =
        (g_fwd m s).restrictOpenOfSubset (inf_le_right : E0.V n ⊓ E0.V m ≤ E0.V m) := by
    intro n m s hs
    have : SigmaCompactSpace (E0.V n) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (E0.V n).isOpen)
    have : SigmaCompactSpace (E0.V m) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (E0.V m).isOpen)
    have hn : MetricCInfConvergenceOnCompacts
        (fun i => (L_fwd n (ρ i - M0 n)).base.metric s) (g_fwd n s)
        ((E0.G_anc (-1)).restrictOpen (E0.V n)) := by
      intro K hK q ε hε
      obtain ⟨j0, hj0⟩ := hg_fwd_conv n K hK q ε hε
      have hmin : min n m + 1 ≤ n + 1 := Nat.add_le_add_right (min_le_left n m) 1
      exact ⟨j0, fun i hi => hj0 i hi s ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hmin)⟩⟩
    have hm : MetricCInfConvergenceOnCompacts
        (fun i => (L_fwd m (ρ i - M0 m)).base.metric s) (g_fwd m s)
        ((E0.G_anc (-1)).restrictOpen (E0.V m)) := by
      intro K hK q ε hε
      obtain ⟨j0, hj0⟩ := hg_fwd_conv m K hK q ε hε
      have hmin : min n m + 1 ≤ m + 1 := Nat.add_le_add_right (min_le_right n m) 1
      exact ⟨j0, fun i hi => hj0 i hi s ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hmin)⟩⟩
    refine metricCInf_unique_restrictOpenOfSubset_of_eventuallyEq inf_le_left inf_le_right hn hm ?_
    have hev_i : ∀ᶠ i in atTop, max (M0 n) (M0 m) ≤ ρ i :=
      hρ.tendsto_atTop.eventually_ge_atTop (max (M0 n) (M0 m))
    filter_upwards [hev_i] with i hi
    have hin : M0 n ≤ ρ i := (le_max_left _ _).trans hi
    have him : M0 m ≤ ρ i := (le_max_right _ _).trans hi
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    have h1 := hL_fwd_inner n (ρ i - M0 n) s (TopologicalSpace.Opens.inclusion inf_le_left z) v w
    have h2 := hL_fwd_inner m (ρ i - M0 m) s (TopologicalSpace.Opens.inclusion inf_le_right z) v w
    have hsub_n : (ρ i - M0 n) + M0 n = ρ i := Nat.sub_add_cancel hin
    have hsub_m : (ρ i - M0 m) + M0 m = ρ i := Nat.sub_add_cancel him
    change ((L_fwd n (ρ i - M0 n)).base.metric s).inner
        (TopologicalSpace.Opens.inclusion inf_le_left z) v w =
      ((L_fwd m (ρ i - M0 m)).base.metric s).inner
        (TopologicalSpace.Opens.inclusion inf_le_right z) v w
    rw [h1, h2]
    have hcast1 : ∀ a (ha : a = ρ i),
        ((S_parab (E0.f (E0.ψ a))).base.metric s).inner
          (E0.F.partialDiffeomorph (E0.ψ a) z)
          (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ a)) z v)
          (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ a)) z w) =
        ((S_parab (E0.f (E0.ψ (ρ i)))).base.metric s).inner
          (E0.F.partialDiffeomorph (E0.ψ (ρ i)) z)
          (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ (ρ i))) z v)
          (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ (ρ i))) z w) := by
      rintro a rfl
      rfl
    exact (hcast1 _ hsub_n).trans (hcast1 _ hsub_m).symm
  have hG_piece_ex : ∀ m : ℕ,
      ∃ G_m : ℝ → SmoothRiemannianMetric I3 E0.P.M,
        IsSolutionOn ({ base.metric := G_m } : SolutionOn (I := I3) (M := E0.P.M)
          (RealTimeInterval.closed (-1) ((m + 1 : ℕ) : ℝ)
            (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; push_cast; linarith))) ∧
        ∀ k s, s ∈ Icc (-1 : ℝ) ((m + 1 : ℕ) : ℝ) →
          (G_m s).restrictOpen (E0.V (k + m)) = g_fwd (k + m) s := by
    intro m
    let U_m : ℕ → TopologicalSpace.Opens E0.P.M := fun k => E0.V (k + m)
    have hcover_m : ∀ x : E0.P.M, ∃ k : ℕ, x ∈ U_m k := fun x =>
      let ⟨k, hk⟩ := hcover x
      ⟨k, hV_mono (Nat.le_add_right k m) hk⟩
    let D_m : RealTimeInterval :=
      RealTimeInterval.closed (-1) ((m + 1 : ℕ) : ℝ)
        (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; push_cast; linarith)
    have hsol_m : ∀ k, IsSolutionOn ({ base.metric := g_fwd (k + m) } :
        SolutionOn (I := I3) (M := U_m k) D_m) := by
      intro k
      have hk1 : m + 1 ≤ k + m + 1 := Nat.add_le_add_right (Nat.le_add_left m k) 1
      have hsl : D_m.carrier ⊆ (D_fwd (k + m)).carrier := fun s hs =>
        ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hk1)⟩
      have hrg : D_m.regular ⊆ (D_fwd (k + m)).regular := fun s hs =>
        ⟨hs.1, hs.2.trans_le (Nat.cast_le.mpr hk1)⟩
      exact isSolutionOn_timeRestrict (hg_fwd_sol (k + m)) hsl hrg
    have hcompat_m : ∀ k1 k2 s, s ∈ D_m.carrier →
        (g_fwd (k1 + m) s).restrictOpenOfSubset (inf_le_left : U_m k1 ⊓ U_m k2 ≤ U_m k1) =
          (g_fwd (k2 + m) s).restrictOpenOfSubset (inf_le_right : U_m k1 ⊓ U_m k2 ≤ U_m k2) := by
      intro k1 k2 s hs
      have hmin : m + 1 ≤ min (k1 + m) (k2 + m) + 1 :=
        Nat.add_le_add_right (le_min (Nat.le_add_left m k1) (Nat.le_add_left m k2)) 1
      have hs_min : s ∈ Icc (-1 : ℝ) ((min (k1 + m) (k2 + m) + 1 : ℕ) : ℝ) :=
        ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hmin)⟩
      exact hfwd_compat (k1 + m) (k2 + m) s hs_min
    exact exists_solution_of_compatible_open_cover U_m hcover_m
      (fun k => g_fwd (k + m)) hsol_m hcompat_m
  choose G_piece hG_piece_sol hG_piece_res using hG_piece_ex
  have hG_piece_agree : ∀ m1 m2 : ℕ, ∀ s ∈ Icc (-1 : ℝ) ((min m1 m2 + 1 : ℕ) : ℝ),
      G_piece m1 s = G_piece m2 s := by
    intro m1 m2 s hs
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    obtain ⟨k, hk⟩ := hcover x
    let n : ℕ := k + max m1 m2
    have hxn : x ∈ E0.V n := hV_mono (Nat.le_add_right k (max m1 m2)) hk
    let k1 : ℕ := k + (max m1 m2 - m1)
    let k2 : ℕ := k + (max m1 m2 - m2)
    have hn1 : k1 + m1 = n := by dsimp only [k1, n]; omega
    have hn2 : k2 + m2 = n := by dsimp only [k2, n]; omega
    have hs1 : s ∈ Icc (-1 : ℝ) ((m1 + 1 : ℕ) : ℝ) :=
      ⟨hs.1, hs.2.trans (Nat.cast_le.mpr (Nat.add_le_add_right (min_le_left m1 m2) 1))⟩
    have hs2 : s ∈ Icc (-1 : ℝ) ((m2 + 1 : ℕ) : ℝ) :=
      ⟨hs.1, hs.2.trans (Nat.cast_le.mpr (Nat.add_le_add_right (min_le_right m1 m2) 1))⟩
    have h1 := congrArg (fun g => g.inner ⟨x, hn1 ▸ hxn⟩ v w) (hG_piece_res m1 k1 s hs1)
    have h2 := congrArg (fun g => g.inner ⟨x, hn2 ▸ hxn⟩ v w) (hG_piece_res m2 k2 s hs2)
    rw [restrictOpen_inner_val] at h1 h2
    have hcast : ∀ a (ha : a = n), ((g_fwd a s).inner ⟨x, ha ▸ hxn⟩) v w =
        ((g_fwd n s).inner ⟨x, hxn⟩) v w := by
      rintro a rfl
      rfl
    exact (h1.trans (hcast _ hn1)).trans (h2.trans (hcast _ hn2)).symm
  have hG_piece_0 : ∀ m : ℕ, G_piece m 0 = E0.P.metric := by
    intro m
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    obtain ⟨k, hk⟩ := hcover x
    have hxk : x ∈ E0.V (k + m) := hV_mono (Nat.le_add_right k m) hk
    have hres := congrArg (fun g => g.inner ⟨x, hxk⟩ v w)
      (hG_piece_res m k 0 ⟨by norm_num, Nat.cast_nonneg _⟩)
    have hres2 := congrArg (fun g => g.inner ⟨x, hxk⟩ v w) (hg_fwd_anc0 (k + m))
    exact (restrictOpen_inner_val _ (E0.V (k + m)) x hxk v w).symm.trans
      ((hres.trans hres2).trans (restrictOpen_inner_val _ (E0.V (k + m)) x hxk v w))
  let G_eternal : ℝ → SmoothRiemannianMetric I3 E0.P.M := fun s =>
    if s ≤ 0 then E0.G_anc s else G_piece (Nat.ceil s) s
  have hG_eternal_le0 : ∀ s : ℝ, s ≤ 0 → G_eternal s = E0.G_anc s := fun s hs => by
    simp only [G_eternal, ite_eq_left hs]
  have hG_eternal_piece : ∀ m : ℕ, ∀ s ∈ Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ),
      G_eternal s = G_piece m s := by
    intro m s hs
    by_cases hs0 : s ≤ 0
    · have hse : s = 0 := le_antisymm hs0 hs.1
      subst s
      rw [hG_eternal_le0 0 le_rfl, E0.hG_anc0, (hG_piece_0 m).symm]
    · simp only [G_eternal, ite_eq_right hs0]
      have hceil : s ≤ ((Nat.ceil s + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil s
        push_cast; linarith
      have hs_min : s ∈ Icc (-1 : ℝ) ((min (Nat.ceil s) m + 1 : ℕ) : ℝ) := by
        refine ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hs.1, ?_⟩
        rcases min_cases (Nat.ceil s) m with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]; exact hceil
        · rw [hmin]; exact hs.2
      exact hG_piece_agree (Nat.ceil s) m s hs_min
  have hG_eternal_sol : IsSolutionOn ({ base.metric := G_eternal } :
      SolutionOn (I := I3) (M := E0.P.M) allTimeInterval) := by
    apply isSolutionOn_of_locally
    intro s _
    obtain ⟨m, hm⟩ := exists_nat_gt |s|
    have hm1_neg : -((m + 1 : ℕ) : ℝ) < s := by
      have : -((m : ℝ)) < s := neg_lt_of_abs_lt hm
      push_cast; linarith
    have hm1_pos : s < ((m + 1 : ℕ) : ℝ) := by
      have : s < (m : ℝ) := lt_of_abs_lt hm
      push_cast; linarith
    let a : ℝ := -((m + 1 : ℕ) : ℝ)
    let b : ℝ := ((m + 1 : ℕ) : ℝ)
    have ha : a < 0 := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      dsimp only [a]; push_cast; linarith
    have hb : (0 : ℝ) < b := by dsimp only [b]; positivity
    have hLa : IsSolutionOn ({ base.metric := E0.G_anc } :
        SolutionOn (I := I3) (M := E0.P.M) (RealTimeInterval.closed a 0 ha.le)) :=
      isSolutionOn_timeRestrict E0.hG_anc_sol (fun _ hu => hu.2) (fun _ hu => hu.2)
    have hRb : IsSolutionOn ({ base.metric := G_piece m } :
        SolutionOn (I := I3) (M := E0.P.M) (RealTimeInterval.closed 0 b hb.le)) :=
      isSolutionOn_timeRestrict (hG_piece_sol m)
        (fun _ hu => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hu.1, hu.2⟩)
        (fun _ hu => ⟨(by norm_num : (-1 : ℝ) < 0).trans hu.1, hu.2⟩)
    have hL_reg := solution_metricCLMSection_contMDiffOn_closed
      ({ base.metric := E0.G_anc } : SolutionOn (I := I3) (M := E0.P.M) ancientTimeInterval)
      E0.hG_anc_sol (by linarith : a - 1 < a) ha (fun _ hh => hh.2) (fun _ hh => hh.2)
    have hR_reg := solution_metricCLMSection_contMDiffOn_closed _ (hG_piece_sol m)
      (by norm_num : (-1 : ℝ) < 0) hb (fun _ hh => hh) (fun _ hh => hh)
    have hpdeL : ∀ t_1 ∈ Ioo a 0, ∀ (x : E0.P.M) (v w : TangentSpace I3 x),
        HasDerivAt (fun s => (E0.G_anc s).inner x v w)
          (-2 * ricciTensor (E0.G_anc t_1) x v w) t_1 := fun t_1 ht_1 x v w =>
      (metricPDE_Icc _ hLa (fun _ hh => hh) (fun _ hh => hh) t_1
        (Ioo_subset_Icc_self ht_1) x v w).hasDerivAt (Icc_mem_nhds ht_1.1 ht_1.2)
    have hpdeR : ∀ t_1 ∈ Ioo 0 b, ∀ (x : E0.P.M) (v w : TangentSpace I3 x),
        HasDerivAt (fun s => (G_piece m s).inner x v w)
          (-2 * ricciTensor (G_piece m t_1) x v w) t_1 := fun t_1 ht_1 x v w =>
      (metricPDE_Icc _ hRb (fun _ hh => hh) (fun _ hh => hh) t_1
        (Ioo_subset_Icc_self ht_1) x v w).hasDerivAt (Icc_mem_nhds ht_1.1 ht_1.2)
    have hmatch : E0.G_anc 0 = G_piece m 0 := E0.hG_anc0.trans (hG_piece_0 m).symm
    have hseam := isSolutionOn_ite_of_ricciFlow E0.G_anc (G_piece m) ha hb hL_reg hR_reg
      hpdeL hpdeR hmatch
    have hseam_eq := hseam.congr_metric (h := G_eternal) fun u hu => by
      dsimp only
      by_cases hu0 : u ≤ 0
      · rw [ite_eq_left hu0, hG_eternal_le0 u hu0]
      · rw [ite_eq_right hu0, hG_eternal_piece m u ⟨(not_le.mp hu0).le, hu.2⟩]
    refine ⟨a, b, ⟨hm1_neg, hm1_pos⟩, ?_⟩
    have hsub_sol : IsSolutionOn ({ base.metric := G_eternal } :
        SolutionOn (I := I3) (M := E0.P.M)
          (RealTimeInterval.openInterval a b s ⟨hm1_neg, hm1_pos⟩)) :=
      isSolutionOn_timeRestrict hseam_eq Ioo_subset_Icc_self Subset.rfl
    exact hsub_sol
  have hcurv_anc : ∀ s : ℝ, s ≤ 0 → ∀ x : E0.P.M,
      curvDerivNorm (I := I3) 0 (E0.G_anc s) x ≤ 1 := by
    intro s hs x
    obtain ⟨k0, hk0⟩ := hcover x
    let k : ℕ := max (Nat.ceil (-s)) k0
    have hxk : x ∈ E0.V k := hV_mono (le_max_right _ _) hk0
    have hs_mem : s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := by
      have hk1 : -s ≤ ((k + 1 : ℕ) : ℝ) := by
        have hceil := Nat.le_ceil (-s)
        have hkc : (Nat.ceil (-s) : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr (le_max_left (Nat.ceil (-s)) k0)
        push_cast; linarith
      exact ⟨by linarith, hs⟩
    let gseq : ℕ → SmoothRiemannianMetric I3 (E0.V k) := fun i =>
      localPullMetric (h k (E0.f (E0.ψ (i + M0 k))) s)
        (E0.φ k (E0.ψ (i + M0 k)) ((hM0N k).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))))
        (E0.hφ k (E0.ψ (i + M0 k)) _)
    have hcp : MetricCPConvergenceOn ({⟨x, hxk⟩} : Set (E0.V k)) 2 gseq
        ((E0.G_anc s).restrictOpen (E0.V k)) (E0.P.metric.restrictOpen (E0.V k)) := by
      intro ε hε
      obtain ⟨j0, hj0⟩ := E0.hconv_anc k ({⟨x, hxk⟩} : Set (E0.V k)) isCompact_singleton 2 ε hε
      refine ⟨j0, fun i hi => ?_⟩
      obtain ⟨hi_n, hmt⟩ := hj0 (i + M0 k) (hi.trans (Nat.le_add_right i (M0 k)))
      exact hmt s hs_mem
    have htend := hcp.tendsto_curvDerivNorm_zero isCompact_singleton (mem_singleton _)
    have hev_one : ∀ᶠ i in atTop, curvDerivNorm (I := I3) 0 (gseq i) ⟨x, hxk⟩ ≤ 1 := by
      have hev_win := ((E0.hf.tendsto_atTop.comp E0.hψ.tendsto_atTop).comp
        (tendsto_add_atTop_nat (M0 k))).eventually (hι.tendsto_atTop.eventually (hwin k))
      have hev_A := ((hAlim_ι.comp (E0.hf.tendsto_atTop.comp E0.hψ.tendsto_atTop)).comp
        (tendsto_add_atTop_nat (M0 k))).eventually_gt_atTop 0
      filter_upwards [hev_win, hev_A] with i hi hAi
      dsimp only [Function.comp_apply] at hAi
      have hi_le : E0.N k ≤ E0.ψ (i + M0 k) :=
        (hM0N k).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))
      dsimp only [gseq]
      rw [curvDerivNorm_localPullMetric, compLocalH_curvDerivNorm]
      have hs' : s ∈ Icc (-((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) := by
        have hk2 : -((k + 2 : ℕ) : ℝ) ≤ -((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact ⟨hk2.trans hs_mem.1, hs.trans (Nat.cast_nonneg _)⟩
      have hrm := (hi (ht_mem _)).2.2 s hs' (E0.φ k (E0.ψ (i + M0 k)) hi_le ⟨x, hxk⟩).1
      have hAs : A (ι (E0.f (E0.ψ (i + M0 k)))) /
          (A (ι (E0.f (E0.ψ (i + M0 k)))) - s) ≤ 1 := by
        have hpos : 0 < A (ι (E0.f (E0.ψ (i + M0 k)))) - s := by linarith
        exact (div_le_one hpos).mpr (by linarith)
      exact hrm.trans hAs
    have hle := le_of_tendsto htend hev_one
    rwa [curvDerivNorm_restrictOpen] at hle
  have hcurv_eternal : ∀ s : ℝ, ∀ x : E0.P.M,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (G_eternal s) x 4
        (metricRm04At (G_eternal s) x)) ≤ 1 := by
    intro s x
    change curvDerivNorm (I := I3) 0 (G_eternal s) x ≤ 1
    by_cases hs : s ≤ 0
    · rw [hG_eternal_le0 s hs]
      exact hcurv_anc s hs x
    · have hs_pos : 0 < s := not_le.mp hs
      let m : ℕ := Nat.ceil s
      have hs_m0 : s ∈ Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) := by
        refine ⟨hs_pos.le, ?_⟩
        have := Nat.le_ceil s
        push_cast; linarith
      have hs_m : s ∈ Icc (-1 : ℝ) ((m + 1 : ℕ) : ℝ) :=
        ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hs_m0.1, hs_m0.2⟩
      obtain ⟨k, hk⟩ := hcover x
      let n : ℕ := k + m
      have hxn : x ∈ E0.V n := hV_mono (Nat.le_add_right k m) hk
      have hs_n : s ∈ Icc (-1 : ℝ) ((n + 1 : ℕ) : ℝ) :=
        ⟨hs_m.1, hs_m.2.trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.le_add_left m k) 1))⟩
      have hcp : MetricCPConvergenceOn ({⟨x, hxn⟩} : Set (E0.V n)) 2
          (fun i => (L_fwd n (ρ i - M0 n)).base.metric s)
          (g_fwd n s) ((E0.G_anc (-1)).restrictOpen (E0.V n)) := by
        intro ε hε
        obtain ⟨j0, hj0⟩ := hg_fwd_conv n ({⟨x, hxn⟩} : Set (E0.V n)) isCompact_singleton 2 ε hε
        exact ⟨j0, fun i hi => hj0 i hi s hs_n⟩
      have htend := hcp.tendsto_curvDerivNorm_zero isCompact_singleton (mem_singleton _)
      have hA_sub : Tendsto (fun i => A (ι (E0.f (E0.ψ (ρ i))))) atTop atTop :=
        hAlim_ι.comp ((E0.hf.tendsto_atTop.comp E0.hψ.tendsto_atTop).comp hρ.tendsto_atTop)
      have hdiv_tend : Tendsto (fun i =>
          A (ι (E0.f (E0.ψ (ρ i)))) / (A (ι (E0.f (E0.ψ (ρ i)))) - s)) atTop (𝓝 1) := by
        have hev_pos : ∀ᶠ i in atTop, s + 1 ≤ A (ι (E0.f (E0.ψ (ρ i)))) :=
          hA_sub.eventually_ge_atTop (s + 1)
        have hsub : Tendsto (fun r : ℝ => (1 - s / r)⁻¹) atTop (𝓝 1) := by
          have h0 : Tendsto (fun r : ℝ => s / r) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h1 : Tendsto (fun r : ℝ => 1 - s / r) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub h0
          rw [sub_zero] at h1
          simpa using h1.inv₀ one_ne_zero
        refine (hsub.comp hA_sub).congr' ?_
        filter_upwards [hev_pos] with i hi
        have hA0 : A (ι (E0.f (E0.ψ (ρ i)))) ≠ 0 := by linarith
        have hAs0 : A (ι (E0.f (E0.ψ (ρ i)))) - s ≠ 0 := by linarith
        dsimp only [Function.comp_apply]
        field_simp [hA0, hAs0]
      have hev_le : ∀ᶠ i in atTop,
          curvDerivNorm (I := I3) 0 ((L_fwd n (ρ i - M0 n)).base.metric s) ⟨x, hxn⟩ ≤
            A (ι (E0.f (E0.ψ (ρ i)))) / (A (ι (E0.f (E0.ψ (ρ i)))) - s) := by
        have hev_M : ∀ᶠ i in atTop, M0 n ≤ ρ i := hρ.tendsto_atTop.eventually_ge_atTop (M0 n)
        have hev_win := ((E0.hf.tendsto_atTop.comp E0.hψ.tendsto_atTop).comp
          hρ.tendsto_atTop).eventually (hι.tendsto_atTop.eventually (hwin n))
        filter_upwards [hev_M, hev_win] with i hiM hwi_f
        have hsub_n : (ρ i - M0 n) + M0 n = ρ i := Nat.sub_add_cancel hiM
        have hi_le : E0.N n ≤ E0.ψ ((ρ i - M0 n) + M0 n) :=
          (hM0N n).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))
        rw [hL_fwd_eq n (ρ i - M0 n) hi_le s, curvDerivNorm_localPullMetric,
          compLocalH_curvDerivNorm]
        simp only [hsub_n]
        have hsn' : s ∈ Icc (-((n + 2 : ℕ) : ℝ)) ((n + 2 : ℕ) : ℝ) :=
          ⟨(by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; push_cast; linarith :
            -((n + 2 : ℕ) : ℝ) ≤ -1).trans hs_n.1, hs_n.2.trans (Nat.cast_le.mpr (Nat.le_succ _))⟩
        exact (hwi_f (ht_mem _)).2.2 s hsn' _
      have hle := le_of_tendsto_of_tendsto htend hdiv_tend hev_le
      have hgn : (G_piece m s).restrictOpen (E0.V n) = g_fwd n s := hG_piece_res m k s hs_m
      rw [← hgn, curvDerivNorm_restrictOpen] at hle
      rwa [hG_eternal_piece m s hs_m0]
  have hcomplete_eternal : ∀ s : ℝ, RiemannianMetricComplete (I := I3) (G_eternal s) := by
    intro s
    let m : ℕ := Nat.ceil |s| + 1
    have hsm : s ∈ Icc (-((m : ℕ) : ℝ)) ((m : ℕ) : ℝ) := by
      have hm1 : |s| ≤ (m : ℝ) := by
        have := Nat.le_ceil |s|
        dsimp only [m]
        push_cast; linarith
      exact abs_le.mp hm1
    have h0m : (0 : ℝ) ∈ Icc (-((m : ℕ) : ℝ)) ((m : ℕ) : ℝ) :=
      ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
    have hcurv_sq : ∀ r ∈ Icc (-((m : ℕ) : ℝ)) ((m : ℕ) : ℝ), ∀ x : E0.P.M,
        Tensor0SBundle.normSq0S (I := I3) (G_eternal r) x 4
          (({ base.metric := G_eternal } : SolutionOn (I := I3) (M := E0.P.M)
            allTimeInterval).base.rm04 r x) ≤ 1 := by
      intro r _ x
      have h1 := hcurv_eternal r x
      have hsq : Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (G_eternal r) x 4
          (metricRm04At (G_eternal r) x)) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (Tensor0SBundle.normSq0S_nonneg _ _ _ _), one_pow] at hsq
      simpa only [SolutionFamily.rm04, metricRm04_apply] using hsq
    have h0_comp : RiemannianMetricComplete (I := I3) (G_eternal 0) := by
      rw [hG_eternal_le0 0 le_rfl, E0.hG_anc0]
      exact ⟨E0.hPc⟩
    exact complete_of_curvature_bound ({ base.metric := G_eternal } :
        SolutionOn (I := I3) (M := E0.P.M) allTimeInterval) hG_eternal_sol
      (fun _ _ => by rw [allTimeInterval_carrier]; exact Set.mem_univ _)
      (fun _ _ => by rw [allTimeInterval_regular]; exact Set.mem_univ _)
      hcurv_sq hsm h0m h0_comp
  exact ⟨{
    ρ := ρ
    hρ := hρ
    M0 := M0
    hM0N := hM0N
    hM0_win := hM0_win
    G_eternal := G_eternal
    hG_eternal_le0 := hG_eternal_le0
    hG_eternal_sol := hG_eternal_sol
    hcurv_eternal := hcurv_eternal
    hcomplete_eternal := hcomplete_eternal }⟩

private theorem compares_eternal_on_component
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    {g0 : SmoothRiemannianMetric I3 M} {hfin : maximalTime g0 < ⊤}
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax (M := M) g0 Tj p t Q A) {hQ : ∀ j, 0 < Q j}
    {C : TopologicalSpace.Opens M} (hC_ne : Nonempty C) (hC_closed : IsClosed (C : Set M))
    [SigmaCompactSpace C]
    {ι : ℕ → ℕ} {hp_mem : ∀ i, p (ι i) ∈ (C : Set M)}
    (E0 : AncientExtractionPack g0 hfin Tj p t Q A hQ C ι hp_mem)
    (F0 : ForwardEternalData E0) :
    let subseq := fun i => E0.f (E0.ψ (F0.ρ i))
    let maps := fun i =>
      (E0.F.partialDiffeomorph (E0.ψ (F0.ρ i))).trans (subtypeVal C hC_ne)
    ∀ (K : Set E0.P.M), IsCompact K → ∀ eps : ℝ, 0 < eps → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ i in atTop, K ⊆ (maps i).source ∧
        Nonempty (MetricComparisonOn F0.G_eternal
          (fun s => scaleMetric (Q (ι (subseq i))) (hQ (ι (subseq i)))
            (maximalFlowMetric (I := I3) g0
              (t (ι (subseq i)) + s / Q (ι (subseq i)))))
          (maps i) K (Icc (-eps) 0) k η) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_closed.isCompact
  have : ConnectedSpace E0.P.M := E0.hPconn
  have : PreconnectedSpace E0.P.M := E0.hPconn.toPreconnectedSpace
  have ⟨hS_C, ht_mem, hmetric_eq, _⟩ :=
    rescaled_window_and_curv_on_component g0 hfin hpp hQ C
  let S_parab (i : ℕ) :=
    parabolicSolution (compMaxFlowSol g0 hfin C)
      (t (ι i)) (Q (ι i)) (hQ (ι i)) (ht_mem (ι i))
  have hS_parab (i : ℕ) : IsSolutionOn (S_parab i) :=
    parabolicSolution_isSolutionOn _ hS_C _ (Q (ι i)) (hQ (ι i)) _
  let h := compLocalH t Q hQ g0 C ι p hp_mem
  have hV_mono : Monotone E0.V := by
    intro k l hkl z hz
    change z ∈ (E0.V l : Set E0.P.M)
    have hz' : z ∈ (E0.V k : Set E0.P.M) := hz
    rw [E0.hV] at hz' ⊢
    refine riemannianBallOf_mono _ _ ?_ hz'
    have : ((k + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  intro subseq maps K hK eps heps order η hη
  have hK_cov : ∃ n : ℕ, K ⊆ (E0.V n : Set E0.P.M) := by
    have hdist_bnd : ∃ R : ℝ, ∀ x ∈ K,
        riemannianEDistOf E0.P.metric E0.P.basepoint x < ENNReal.ofReal R := by
      by_cases hKne : K.Nonempty
      · have hc : ContinuousOn
            (fun x : E0.P.M => (riemannianEDistOf E0.P.metric E0.P.basepoint x).toReal) K :=
          ENNReal.continuousOn_toReal.comp
            (Geometry.Riemannian.continuous_riemannianEDist E0.P.metric E0.P.basepoint).continuousOn
            (fun x _ => riemannianEDistOf_ne_top E0.P.metric E0.P.basepoint x)
        obtain ⟨x0, _, hx0⟩ := hK.exists_isMaxOn hKne hc
        refine ⟨(riemannianEDistOf E0.P.metric E0.P.basepoint x0).toReal + 1, fun x hx => ?_⟩
        refine (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr ?_
        have hmx : (riemannianEDistOf E0.P.metric E0.P.basepoint x).toReal ≤
            (riemannianEDistOf E0.P.metric E0.P.basepoint x0).toReal := hx0 hx
        linarith [hmx, ENNReal.toReal_nonneg (a := riemannianEDistOf E0.P.metric E0.P.basepoint x0)]
      · rw [not_nonempty_iff_eq_empty] at hKne
        subst hKne
        exact ⟨1, fun _ hx => absurd hx (mem_empty_iff_false _).mp⟩
    obtain ⟨R, hR⟩ := hdist_bnd
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * R)
    refine ⟨n, fun x hx => ?_⟩
    rw [E0.hV]
    exact (hR x hx).trans
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; linarith))
  obtain ⟨n0, hn0⟩ := hK_cov
  let n : ℕ := max n0 (Nat.ceil eps + 1)
  have hKn : K ⊆ (E0.V n : Set E0.P.M) := hn0.trans (hV_mono (le_max_left _ _))
  have hJsub : Icc (-eps) 0 ⊆ Icc (-((n + 1 : ℕ) : ℝ)) 0 := by
    intro s hs
    have hn_ge : eps ≤ ((n + 1 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil eps
      have hn1 : Nat.ceil eps + 1 ≤ n := le_max_right _ _
      have : (Nat.ceil eps : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((Nat.le_succ _).trans hn1)
      push_cast; linarith
    exact ⟨by linarith [hs.1], hs.2⟩
  let D_n : RealTimeInterval :=
    RealTimeInterval.closed (-((n + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))
  let a_n : ℝ := -((n + 2 : ℕ) : ℝ)
  let c_n : ℝ := -((n + 1 : ℕ) : ℝ)
  let b_n : ℝ := 0
  have hac : a_n < c_n := by dsimp only [a_n, c_n]; push_cast; linarith
  have hcb : c_n < b_n := by dsimp only [c_n, b_n]; push_cast; linarith
  have hG_n : IsSolutionOn ({ base.metric := E0.G_anc } :
      SolutionOn (I := I3) (M := E0.P.M) D_n) :=
    isSolutionOn_timeRestrict E0.hG_anc_sol (fun _ hh => hh.2) (fun _ hh => hh.2)
  have hev_M : ∀ᶠ i in atTop, F0.M0 n ≤ F0.ρ i :=
    F0.hρ.tendsto_atTop.eventually_ge_atTop (F0.M0 n)
  obtain ⟨J1, hJ1⟩ := eventually_atTop.mp hev_M
  have hS_sh_ex : ∀ i : ℕ, ∃ S' : SolutionOn (I := I3) (M := E0.V n) D_n,
      IsSolutionOn S' ∧
      ∀ s (x : E0.V n) (v w : TangentSpace I3 x),
        (S'.base.metric s).inner x v w =
          ((S_parab (subseq (i + J1))).base.metric s).inner
            (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1))) x)
            (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1)))) x v)
            (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1)))) x w) := by
    intro i
    have hiM := hJ1 (i + J1) (Nat.le_add_left J1 i)
    have h_ge : E0.N n ≤ E0.ψ (F0.ρ (i + J1)) :=
      (F0.hM0N n).trans (hiM.trans (E0.hψ.id_le _))
    have hslab : D_n.carrier ⊆
        (parabolicInterval _ (t (ι (subseq (i + J1))))
          (Q (ι (subseq (i + J1)))) (ht_mem _)).carrier := fun _ hs =>
      (F0.hM0_win n (F0.ρ (i + J1)) hiM (ht_mem _)).1 ⟨hs.1, hs.2.trans (Nat.cast_nonneg _)⟩
    have hreg : D_n.regular ⊆
        (parabolicInterval _ (t (ι (subseq (i + J1))))
          (Q (ι (subseq (i + J1)))) (ht_mem _)).regular := fun _ hs =>
      (F0.hM0_win n (F0.ρ (i + J1)) hiM (ht_mem _)).2
        ⟨hs.1.le, hs.2.le.trans (Nat.cast_nonneg _)⟩
    have : SigmaCompactSpace (E0.V n) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (E0.V n).isOpen)
    exact Perelman.KappaSolutions.exists_local_solution_of_partialDiffeomorph
      ({ base.metric := (S_parab (subseq (i + J1))).base.metric } :
        SolutionOn (I := I3) (M := C) D_n)
      (isSolutionOn_timeRestrict (hS_parab (subseq (i + J1))) hslab hreg)
      (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1)))) (E0.V n)
      (E0.hVF n (E0.ψ (F0.ρ (i + J1))) h_ge)
  choose S_sh hS_sh hS_sh_inner using hS_sh_ex
  have hS_sh_eq : ∀ i (hi : E0.N n ≤ E0.ψ (F0.ρ (i + J1))) (s : ℝ),
      (S_sh i).base.metric s =
        localPullMetric (h n (subseq (i + J1)) s)
          (E0.φ n (E0.ψ (F0.ρ (i + J1))) hi) (E0.hφ n (E0.ψ (F0.ρ (i + J1))) hi) := by
    intro i hi s
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hS_sh_inner i s x v w, localPullMetric_inner, compLocalH_inner,
      ← hmetric_eq (ι (subseq (i + J1))) (ht_mem _) s]
    have hφ_eq : ((E0.φ n (E0.ψ (F0.ρ (i + J1))) hi x).1 : C) =
        E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1))) x :=
      E0.hφF n (E0.ψ (F0.ρ (i + J1))) hi x
    have hmf := mfderiv_compLocalW_eq t Q hQ g0 C ι p hp_mem (E0.V n) n
      (subseq (i + J1)) (E0.φ n (E0.ψ (F0.ρ (i + J1))) hi) (E0.hφ n (E0.ψ (F0.ρ (i + J1))) hi)
      (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1)))) (E0.hVF n (E0.ψ (F0.ρ (i + J1))) hi)
      (E0.hφF n (E0.ψ (F0.ρ (i + J1))) hi) x
    rw [hφ_eq, hmf v, hmf w]
  have hconv_sh : ∀ L : Set (E0.V n), IsCompact L → ∀ q : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ J0 : ℕ, ∀ i ≥ J0, ∀ s ∈ Icc c_n b_n,
        metricDerivNormSupOn L q ((S_sh i).base.metric s)
          ((E0.G_anc s).restrictOpen (E0.V n)) (E0.P.metric.restrictOpen (E0.V n)) < ε := by
    intro L hL q ε hε
    obtain ⟨j0, hj0⟩ := E0.hconv_anc n L hL q ε hε
    obtain ⟨j1, hj1⟩ := eventually_atTop.mp
      (F0.hρ.tendsto_atTop.eventually_ge_atTop (max j0 (F0.M0 n)))
    refine ⟨j1, fun i hi s hs => ?_⟩
    have hri_max : max j0 (F0.M0 n) ≤ F0.ρ (i + J1) :=
      hj1 (i + J1) (hi.trans (Nat.le_add_right i J1))
    obtain ⟨hi_n, hmt⟩ := hj0 (F0.ρ (i + J1)) ((le_max_left _ _).trans hri_max)
    rw [hS_sh_eq i hi_n s]
    exact hmt s hs
  have hpair_sh : ∀ i s (x : E0.V n) (v w : TangentSpace I3 x),
      ((S_sh i).base.metric s).inner x v w =
        ((critMetric g0 t Q hQ (ι (subseq (i + J1))) s).restrictOpen C).inner
          (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1))) x)
          (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1)))) (x : E0.P.M) v)
          (mfderiv I3 I3 (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1)))) (x : E0.P.M) w) := by
    intro i s x v w
    rw [hS_sh_inner i s x v w, ← hmetric_eq (ι (subseq (i + J1))) _ s]
  have hev_cmp := eventually_metricComparisonOn_of_local_flow_convergence
    (E0.V n) S_sh hS_sh ({ base.metric := E0.G_anc } :
      SolutionOn (I := I3) (M := E0.P.M) D_n) hG_n
    hac hcb rfl Subset.rfl (E0.P.metric.restrictOpen (E0.V n)) hconv_sh
    (fun i s => (critMetric g0 t Q hQ (ι (subseq (i + J1))) s).restrictOpen C)
    (fun i => (E0.F.partialDiffeomorph (E0.ψ (F0.ρ (i + J1))) : E0.P.M → C))
    hpair_sh (uniqueDiffOn_Icc (neg_lt_zero.mpr heps)) hJsub hK hKn order hη
  obtain ⟨J2, hJ2⟩ := eventually_atTop.mp hev_cmp
  refine eventually_atTop.mpr ⟨J1 + J2, fun i hi => ?_⟩
  have hiM : F0.M0 n ≤ F0.ρ i := hJ1 i ((Nat.le_add_right _ _).trans hi)
  have hKn_src : K ⊆ (E0.F.partialDiffeomorph (E0.ψ (F0.ρ i))).source := fun x hx =>
    E0.hVF n (E0.ψ (F0.ρ i)) ((F0.hM0N n).trans (hiM.trans (E0.hψ.id_le _))) (hKn hx)
  refine ⟨fun x hx => ⟨hKn_src hx, trivial⟩, ?_⟩
  obtain ⟨Cm⟩ := hJ2 (i - J1) (Nat.le_sub_of_add_le' hi)
  have hi_sub : (i - J1) + J1 = i := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans hi)
  have hCm0 : Nonempty (MetricComparisonOn E0.G_anc
      (fun s => (critMetric g0 t Q hQ (ι (subseq ((i - J1) + J1))) s).restrictOpen C)
      (E0.F.partialDiffeomorph (E0.ψ (F0.ρ ((i - J1) + J1)))) K (Icc (-eps) 0) order η) := ⟨Cm⟩
  rw [hi_sub] at hCm0
  obtain ⟨Cm'⟩ := hCm0
  obtain ⟨Cm_M⟩ := metricComparisonOn_comp_subtypeVal C hC_ne hKn_src Cm'
  exact Cm_M.congr_reference (fun s hs => F0.hG_eternal_le0 s hs.2)

private theorem nonneg_limitFlowDataOn
    {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (G : ℝ → SmoothRiemannianMetric I3 N) (p₀ : N)
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I3) (M := N) ancientTimeInterval))
    (r : ℝ)
    (hcone : ∀ x : N, metricAlgebraicCurvatureTensorAt (G r) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I3)) :
    PointedFlowNonnegativeCurvatureOperator (I := I3) (limitFlowDataOn G p₀ hG) r := by
  intro x n c v w
  have hh := (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hcone x)) n c v w
  have h1 : algebraicCurvatureOperatorQuadraticEval (I := I3) (M := N)
      (metricAlgebraicCurvatureTensorAt (G r) x) c v w =
      ∑ i, ∑ j, c i * c j *
        (limitFlowDataOn G p₀ hG).S.base.rm04 r x (vec4 (I := I3) (v i) (w i) (w j) (v j)) :=
    rfl
  rw [h1] at hh
  exact hh

private theorem metricComplete_atTime_limitFlowDataOn
    {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (G : ℝ → SmoothRiemannianMetric I3 N) (p₀ : N)
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I3) (M := N) ancientTimeInterval))
    (r : ℝ) (hc : RiemannianMetricComplete (I := I3) (G r)) :
    MetricComplete (I := I3) ((limitFlowDataOn G p₀ hG).atTime (I := I3) r) :=
  hc.complete

private theorem exists_eternalLimit_via_component
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [IsManifold I3 1 M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I3 M] [T2Space (TangentBundle I3 M)]
    (g0 : SmoothRiemannianMetric I3 M) (hfin : maximalTime g0 < ⊤)
    {Tj : ℕ → ℝ} {p : ℕ → M} {t Q A : ℕ → ℝ}
    (hpp : PointPickingDataMax (M := M) g0 Tj p t Q A) (hQ : ∀ j, 0 < Q j) :
    ∃ (ι : ℕ → ℕ) (hι : StrictMono ι),
      Nonempty (EternalLimit g0 (Tj ∘ ι) (p ∘ ι) (t ∘ ι) (Q ∘ ι) (A ∘ ι)
        (hpp.1.comp hι) (fun j => hQ (ι j))) := by
  classical
  obtain ⟨C, ι, hι, hC_ne, hC_closed, hC_conn, hpC⟩ :=
    exists_clopen_connectedComponent_subseq p
  have : SigmaCompactSpace C :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 C.isOpen)
  obtain ⟨E0⟩ := extract_ancient_on_component g0 hfin hpp hQ C hC_closed hC_conn ι hι hpC
  obtain ⟨F0⟩ := extend_forward_and_glue_on_component hpp hC_closed hι E0
  have hG_anc_sol' : IsSolutionOn ({ base.metric := F0.G_eternal } :
      SolutionOn (I := I3) (M := E0.P.M) ancientTimeInterval) :=
    isSolutionOn_timeRestrict F0.hG_eternal_sol
      (fun _ _ => by rw [allTimeInterval_carrier]; exact Set.mem_univ _)
      (fun _ _ => by rw [allTimeInterval_regular]; exact Set.mem_univ _)
  let F_lim := limitFlowDataOn F0.G_eternal E0.P.basepoint hG_anc_sol'
  have hP0 : E0.P.basepoint ∈ E0.V 0 := by
    change E0.P.basepoint ∈ (E0.V 0 : Set E0.P.M)
    rw [E0.hV]
    change riemannianEDistOf E0.P.metric E0.P.basepoint E0.P.basepoint <
      ENNReal.ofReal (((0 + 1 : ℕ) : ℝ) / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  let h := compLocalH t Q hQ g0 C ι p hpC
  have hcp0 : MetricCPConvergenceOn ({⟨E0.P.basepoint, hP0⟩} : Set (E0.V 0)) 2
      (fun i => localPullMetric (h 0 (E0.f (E0.ψ (i + F0.M0 0))) 0)
        (E0.φ 0 (E0.ψ (i + F0.M0 0))
          ((F0.hM0N 0).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))))
        (E0.hφ 0 (E0.ψ (i + F0.M0 0)) _))
      ((E0.G_anc 0).restrictOpen (E0.V 0)) (E0.P.metric.restrictOpen (E0.V 0)) := by
    intro ε hε
    obtain ⟨j0, hj0⟩ := E0.hconv_anc 0 ({⟨E0.P.basepoint, hP0⟩} : Set (E0.V 0))
      isCompact_singleton 2 ε hε
    refine ⟨j0, fun i hi => ?_⟩
    obtain ⟨_, hmt⟩ := hj0 (i + F0.M0 0) (hi.trans (Nat.le_add_right i (F0.M0 0)))
    exact hmt 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg _), le_rfl⟩
  have htend0 := hcp0.tendsto_curvDerivNorm_zero isCompact_singleton (mem_singleton _)
  have hev1 : ∀ᶠ i in atTop,
      curvDerivNorm (I := I3) 0
        (localPullMetric (h 0 (E0.f (E0.ψ (i + F0.M0 0))) 0)
          (E0.φ 0 (E0.ψ (i + F0.M0 0))
            ((F0.hM0N 0).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))))
          (E0.hφ 0 (E0.ψ (i + F0.M0 0)) _)) ⟨E0.P.basepoint, hP0⟩ = 1 := by
    refine Eventually.of_forall fun i => ?_
    have hi_le : E0.N 0 ≤ E0.ψ (i + F0.M0 0) :=
      (F0.hM0N 0).trans ((Nat.le_add_left _ _).trans (E0.hψ.id_le _))
    rw [curvDerivNorm_localPullMetric, compLocalH_curvDerivNorm]
    have hpt : (E0.φ 0 (E0.ψ (i + F0.M0 0)) hi_le ⟨E0.P.basepoint, hP0⟩).1 =
        ⟨p (ι (E0.f (E0.ψ (i + F0.M0 0)))), hpC (E0.f (E0.ψ (i + F0.M0 0)))⟩ := by
      rw [E0.hφF 0 (E0.ψ (i + F0.M0 0)) hi_le ⟨E0.P.basepoint, hP0⟩]
      exact E0.F.basepoint_map (E0.ψ (i + F0.M0 0))
    rw [hpt, curvDerivNorm_restrictOpen]
    change curvDerivNorm 0 (scaleMetric (Q (ι (E0.f (E0.ψ (i + F0.M0 0)))))
        (hQ (ι (E0.f (E0.ψ (i + F0.M0 0)))))
      (maximalFlowMetric g0 (t (ι (E0.f (E0.ψ (i + F0.M0 0)))) +
        0 / Q (ι (E0.f (E0.ψ (i + F0.M0 0)))))))
      (p (ι (E0.f (E0.ψ (i + F0.M0 0))))) = 1
    rw [zero_div, add_zero, curvDerivNorm_zero_scaleMetric]
    have hQdef := hpp.1.2.2.2.1 (ι (E0.f (E0.ψ (i + F0.M0 0))))
    have hcn : curvDerivNorm (I := I3) 0 (maximalFlowMetric g0 (t (ι (E0.f (E0.ψ (i + F0.M0 0))))))
        (p (ι (E0.f (E0.ψ (i + F0.M0 0))))) = Q (ι (E0.f (E0.ψ (i + F0.M0 0)))) := hQdef.symm
    rw [hcn]
    exact inv_mul_cancel₀ (hQ (ι (E0.f (E0.ψ (i + F0.M0 0))))).ne'
  have hval1 : curvDerivNorm (I := I3) 0 ((E0.G_anc 0).restrictOpen (E0.V 0))
      ⟨E0.P.basepoint, hP0⟩ = 1 :=
    tendsto_nhds_unique htend0 (tendsto_const_nhds.congr' (hev1.mono fun _ h => h.symm))
  rw [curvDerivNorm_restrictOpen, ← F0.hG_eternal_le0 0 le_rfl] at hval1
  have hbase_notFlat : PointedFlowNotFlat (I := I3) F_lim := by
    refine ⟨0, Set.mem_Iic.mpr le_rfl, E0.P.basepoint, ?_⟩
    change Tensor0SBundle.normSq0S (I := I3) (F0.G_eternal 0) E0.P.basepoint 4
        (metricRm04 (I := I3) (F0.G_eternal 0) E0.P.basepoint) ≠ 0
    have hsq1 : Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (F0.G_eternal 0) E0.P.basepoint 4
        (metricRm04 (I := I3) (F0.G_eternal 0) E0.P.basepoint)) = 1 := hval1
    intro h0
    rw [h0, Real.sqrt_zero] at hsq1
    exact zero_ne_one hsq1
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hnonneg : ∀ r ∈ ancientTimeInterval.carrier,
      PointedFlowNonnegativeCurvatureOperator (I := I3) F_lim r := fun r hr =>
    nonneg_limitFlowDataOn F0.G_eternal E0.P.basepoint hG_anc_sol' r fun x => by
      rw [F0.hG_eternal_le0 r hr]
      exact E0.hcone_anc r hr x
  have hcompl : ∀ r ∈ ancientTimeInterval.carrier,
      MetricComplete (I := I3) (F_lim.atTime (I := I3) r) := fun r _ =>
    metricComplete_atTime_limitFlowDataOn F0.G_eternal E0.P.basepoint hG_anc_sol' r
      (F0.hcomplete_eternal r)
  have hscalar_bd : PointedFlowScalarBounded (I := I3) F_lim
      ((Module.finrank ℝ E3 : ℝ) ^ 2 * 1) := by
    intro r hr x
    change 0 ≤ metricScalarAt (F_lim.S.base.metric r) x ∧
      metricScalarAt (F_lim.S.base.metric r) x ≤ (Module.finrank ℝ E3 : ℝ) ^ 2 * 1
    have heq : F_lim.S.base.metric r = F0.G_eternal r := rfl
    rw [heq]
    refine ⟨?_, ?_⟩
    · exact metricScalarAt_nonnegative_of_curvatureOperator_nonnegative _ x
        (by rw [F0.hG_eternal_le0 r hr]; exact E0.hcone_anc r hr x)
    · have h1 := F0.hcurv_eternal r x
      exact (le_abs_self _).trans ((scalar_abs_le_rm (F0.G_eternal r) x).trans
        (mul_le_mul_of_nonneg_left h1 (by positivity)))
  have hpara_eternal : ∀ ρ_sc : ℝ, 0 < ρ_sc →
      ParabolicallyKappaNoncollapsedBelowScale ({ base.metric := F0.G_eternal } :
        SolutionOn (I := I3) (M := E0.P.M) ancientTimeInterval) (E0.κ₀ / 250) ρ_sc := by
    intro ρ_sc hρ_sc
    refine ⟨hρ_sc, fun tau B hrB hctrl => ?_⟩
    let B' : FlowMetricBall ({ base.metric := E0.G_anc } :
        SolutionOn (I := I3) (M := E0.P.M) ancientTimeInterval) ⟨(tau : ℝ), tau.property⟩ :=
      ⟨B.center, B.radius, B.radius_pos⟩
    have hctrl' : B'.IsParabolicallyRmControlled := by
      refine ⟨hctrl.1, fun s hs y hy => ?_⟩
      have hy' : y ∈ B.set := by
        change riemannianEDistOf (F0.G_eternal tau) B.center y < ENNReal.ofReal B.radius
        rw [F0.hG_eternal_le0 (tau : ℝ) tau.property]
        exact hy
      have hb := hctrl.2 s hs y hy'
      change B.radius ^ 4 * FlowMetricBall.rmNormSq ({ base.metric := E0.G_anc } :
        SolutionOn (I := I3) (M := E0.P.M) ancientTimeInterval) s y ≤ 1
      change B.radius ^ 4 * FlowMetricBall.rmNormSq ({ base.metric := F0.G_eternal } :
        SolutionOn (I := I3) (M := E0.P.M) ancientTimeInterval) s y ≤ 1 at hb
      have hs0 : s ≤ 0 := hs.2.trans tau.property
      simpa only [FlowMetricBall.rmNormSq, SolutionFamily.rm04, metricRm04_apply,
        F0.hG_eternal_le0 s hs0] using hb
    have hnc := (E0.hpara_anc ρ_sc hρ_sc).2 ⟨(tau : ℝ), tau.property⟩ B' hrB hctrl'
    refine ⟨hnc.1, ?_⟩
    have hv := hnc.2
    rw [FlowMetricBall.volume_eq_riemannianVolumeMeasure] at hv ⊢
    dsimp only [FlowMetricBall.set, FlowMetricBall.setAt] at hv ⊢
    rw [F0.hG_eternal_le0 (tau : ℝ) tau.property]
    exact hv
  have hkappa_lim : ∃ κ : ℝ, IsAncientKappaSolution (I := I3) κ F_lim :=
    ⟨E0.κ₀ / 250 / 30 ^ 3, {
      kappa_pos := div_pos (div_pos E0.hκ₀_pos (by norm_num)) (by norm_num)
      carrier_eq := rfl
      regular_eq := rfl
      connected := E0.hPconn
      complete := hcompl
      nonnegativeCurvatureOperator := hnonneg
      globalScalarBound := ⟨_, hscalar_bd⟩
      noncollapsed := pointedFlowNoncollapsedAllScales_of_parabolic_of_curvatureOperator_nonnegative
        F_lim hdim rfl rfl hcompl hnonneg ⟨_, hscalar_bd⟩ hpara_eternal
      notFlat := hbase_notFlat }⟩
  let subseq : ℕ → ℕ := fun i => E0.f (E0.ψ (F0.ρ i))
  have hsubseq : StrictMono subseq := E0.hf.comp (E0.hψ.comp F0.hρ)
  let sub : PartialDiffeomorph I3 I3 C M ∞ := subtypeVal C hC_ne
  let maps : ℕ → PartialDiffeomorph I3 I3 E0.P.M M ∞ := fun i =>
    (E0.F.partialDiffeomorph (E0.ψ (F0.ρ i))).trans sub
  have hmaps_mem : ∀ i : ℕ, E0.P.basepoint ∈ (maps i).source := fun i =>
    ⟨E0.F.base_mem (E0.ψ (F0.ρ i)), trivial⟩
  have hmaps_eq : ∀ i : ℕ, maps i E0.P.basepoint = p (ι (subseq i)) := fun i =>
    congrArg (Subtype.val : C → M) (E0.F.basepoint_map (E0.ψ (F0.ρ i)))
  have hmaps_exh : ExhaustsByOpen (fun i => (maps i).source) := by
    have heq : (fun i => (maps i).source) =
        fun i => (E0.F.partialDiffeomorph (E0.ψ (F0.ρ i))).source := by
      ext i x
      exact and_iff_left trivial
    rw [heq]
    exact E0.F.source_exhausts.comp_subseq (E0.hψ.comp F0.hρ)
  refine ⟨ι, hι, ⟨{
    subseq := subseq
    strictMono := hsubseq
    N := E0.P.M
    topology := E0.P.topology
    charted := E0.P.charted
    smooth := E0.P.smooth
    sigmaCompact := E0.P.sigmaCompact
    t2 := E0.P.t2
    connected := E0.hPconn
    metric := F0.G_eternal
    basepoint := E0.P.basepoint
    eternal := F0.hG_eternal_sol
    solution := hG_anc_sol'
    maps := maps
    kappa := hkappa_lim
    complete := F0.hcomplete_eternal
    curvature_bound := F0.hcurv_eternal
    base_mem := hmaps_mem
    base_eq := hmaps_eq
    exhausts := hmaps_exh
    compares := compares_eternal_on_component hpp hC_ne hC_closed E0 F0 }⟩⟩

end EternalExtractionOnComponent

/-- **Theorem `thm:criterion` Part 1 (`paper/generic-type-i.tex`, line 335)**:
for a closed smooth three-manifold `M`, a finite first singularity of Ricci flow
produces a Bryant blow-up if and only if it is a Type II singularity. -/
theorem thmCriterionPart1
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    ThmCriterionPart1Statement M := by
  unfold ThmCriterionPart1Statement
  intro g
  constructor
  · exact hasTypeIISingularity_of_hasBryantBlowUp g.toMetric
  · intro hII
    by_cases hM : Nonempty M
    swap
    · have : IsEmpty M := not_nonempty_iff.mp hM
      exact absurd hII (not_hasTypeIISingularity_of_isEmpty this g.toMetric)
    have : IsManifold I3 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by decide)
    have : SigmaCompactSpace M := inferInstance
    have : BoundarylessManifold I3 M := inferInstance
    have : T2Space (TangentBundle I3 M) := inferInstance
    have hfin : maximalTime g.toMetric < ⊤ := hII.1
    have hTpos : 0 < (maximalTime g.toMetric).toReal :=
      ENNReal.toReal_pos (maximalTime_pos g.toMetric).ne' hfin.ne
    obtain ⟨Tj, hTj_bd, hTj⟩ := exists_regularTimes hTpos
    obtain ⟨p, t, Q, A, hpp⟩ := typeII_point_picking_max g.toMetric hII Tj
      (fun j => (hTj_bd j).1) (fun j => (hTj_bd j).2) hTj
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (PointPickingData.eventually_scale_pos hpp.1)
    let Tj' := fun j => Tj (j + N0)
    let p' := fun j => p (j + N0)
    let t' := fun j => t (j + N0)
    let Q' := fun j => Q (j + N0)
    let A' := fun j => A (j + N0)
    have hshift : StrictMono (fun j => j + N0) := fun _ _ h => Nat.add_lt_add_right h N0
    have hpp' : PointPickingDataMax (M := M) g.toMetric Tj' p' t' Q' A' :=
      ⟨hpp.1.comp hshift, fun j z hz0 hzT => hpp.2 (j + N0) z hz0 hzT⟩
    have hQ' : ∀ j, 0 < Q' j := fun j => hN0 (j + N0) (Nat.le_add_left N0 j)
    obtain ⟨ι, hι, ⟨E⟩⟩ := exists_eternalLimit_via_component g.toMetric hfin hpp' hQ'
    obtain ⟨h, f, hB, Φ, hΦ⟩ := E.bryant_isometry
    have hlim : BryantLimitAlong g.toMetric ((p' ∘ ι) ∘ E.subseq)
        ((t' ∘ ι) ∘ E.subseq) ((Q' ∘ ι) ∘ E.subseq)
        (fun j => hQ' (ι (E.subseq j))) :=
      bryantLimitAlong_of_limitN (g0 := g.toMetric) (G := E.metric) (p₀ := E.basepoint)
        (φ := E.maps) (fun j => ⟨E.base_mem j, E.base_eq j⟩) E.exhausts E.compares
        ⟨h, f, hB, Φ, hΦ⟩
    exact hasBryantBlowUp_of_bryantLimitAlong g.toMetric
      ((Tj' ∘ ι) ∘ E.subseq) ((p' ∘ ι) ∘ E.subseq) ((t' ∘ ι) ∘ E.subseq)
      ((Q' ∘ ι) ∘ E.subseq) ((A' ∘ ι) ∘ E.subseq)
      ((hpp'.1.comp hι).comp E.strictMono) (fun j => hQ' (ι (E.subseq j))) hfin hlim

end GenericTypeI
