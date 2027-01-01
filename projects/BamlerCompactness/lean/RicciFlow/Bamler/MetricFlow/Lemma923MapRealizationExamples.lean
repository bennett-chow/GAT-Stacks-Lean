/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples
import RicciFlow.Bamler.MetricFlow.CorrespondenceFullExtensionExample
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessExamples
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems

/-!
# Non-vacuity of the realization of Lemma 9.23

The realization `Lemma923Map.Realization` of the maps `φ_k` of the proof of Lemma 9.23
(Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4) is
inhabited, and the lemmas of `Lemma923MapRealization` apply to concrete data with their
conclusions used.

The data is the constant sequence of the one-point flow over `ℝ` with its point mass
(`pointPair`, the constant correspondence `pointCorrespondence`): it satisfies the standing
assumptions of Section 9.4 (`pointPair_setting`). The local flow limit is the constant sequence
of the static point `ℝ⁰` (`pointLimit`, an explicit `LocalFlowLimit` whose limit manifold is `ℝ⁰`
and whose charts are the identity), and the regular charts are the identity chart `onePointChart`
of the one-point flow. Everything is `0`-dimensional, so every distance and every curvature
vanishes; the example shows that the fields of a realization are jointly satisfiable, not the
geometry of the chart construction (CP-1b).

- `metric_inner_eq_zero_of_fin_zero`, `isRicciFlowOn_const_of_fin_zero`: on a manifold modelled
  on `ℝ⁰` every inner product of a metric vanishes, and a metric constant in time is a Ricci flow
  on `ℝ` (used for `pointLimit`).
- `pointRealization`: a realization, along the identity subsequence, on the window `(-1/2, 1/2)`.
- `pointRealization_exists_isGoodTime`: its countable dense set of good times
  (`Realization.exists_countable_dense_isGoodTime`), and a good time of the window.
- `pointRealization_sub_time_mem_Icc`, `pointRealization_restrict_idx`: the re-centred window
  and the restriction.
- `pointPair_exists_timewise`, `pointPair_exists_window`: `Setting.exists_timewise` and
  `Setting.exists_window` for the one-point sequence.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

open MetricFlowPair MetricFlow.Correspondence

/-- `ℝ⁰`, the model of the `0`-dimensional example. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

/-- `ℝ⁰` is a point. -/
private theorem subsingleton_zero : Subsingleton ℝ⁰ :=
  RicciFlow.Geometry.subsingleton_euclideanSpace_of_eq_zero rfl

attribute [local instance] subsingleton_zero

/-! ### The constant one-point sequence -/

/-- The one-point pair over `ℝ`, with the point mass at every time. -/
abbrev pointPair : MetricFlowPair (univ : Set ℝ) :=
  ofConjugateHeatFlow (onePoint _) (FullExtensionExample.onePointConjugate _)
    fun _ => FullExtensionExample.support_dirac_unit

/-- The constant correspondence of the one-point pair. -/
abbrev pointCorrespondence :
    Correspondence.{0, 0} (fun _ : Option ℕ => pointPair.flow) pointPair.times :=
  (constant pointPair.flow Unit).reindex fun _ : Option ℕ => ()

/-- **The standing assumptions of Section 9.4 hold for the constant one-point sequence**: the
interval `ℝ` is left-open without a greatest time, the flows are intrinsic and `0`-concentrated,
and the constant sequence converges on compact time-intervals. -/
theorem pointPair_setting :
    Setting (fun _ : Option ℕ => pointPair) pointCorrespondence univ 0 where
  ordConnected _ := ordConnected_univ
  fullyDefined _ := subset_rfl
  almostAlwaysIntrinsic _ := IsIntrinsic.isAlmostAlwaysIntrinsic fun _ =>
    @isLengthSpace_of_subsingleton _ _ (inferInstanceAs (Subsingleton PUnit.{1}))
  hConcentrated _ := onePoint_isHConcentrated _ 0
  leftOpen _ t _ := ⟨t - 1, mem_univ _, by linarith⟩
  ambient := rfl
  converges := convergesWithinOnCompacts_const pointPair
  terminal tm htm := (by linarith [htm.2 (mem_univ (tm + 1))] : False).elim

/-- The point of the one-point flow at time `0`. -/
abbrev basePoint : pointPair.flow.SpaceTime :=
  ⟨⟨0, mem_univ 0⟩, PUnit.unit⟩

/-- The constant sequence of `basePoint`, together with its limit. -/
theorem extend_basePoint :
    extend (P := fun _ : Option ℕ => pointPair) basePoint (fun _ => basePoint) =
      fun _ => basePoint :=
  funext fun o => by cases o <;> rfl

/-- **The constant sequence of `basePoint` converges to it within the constant correspondence**
(journal Definition 6.10), through journal Theorem 6.13(b). -/
theorem basePoint_converges :
    pointCorrespondence.PointConvergesWithin
      (fun o => (extend (P := fun _ : Option ℕ => pointPair) basePoint (fun _ => basePoint)
        o).time)
      (fun o => (extend (P := fun _ : Option ℕ => pointPair) basePoint (fun _ => basePoint)
        o).point) univ := by
  rw [extend_basePoint]
  exact ((convergesWithinOnCompacts_const pointPair).pointConvergesWithin ordConnected_univ
    (T := 0) (fun _ => mem_univ 0) (mem_univ 0) (fun _ => PUnit.unit) tendsto_const_nhds).1

/-! ### The static point as a local flow limit -/

/-- **The inner products of a metric on a manifold modelled on `ℝ⁰` vanish**: every tangent space
is `ℝ⁰`, a point, so every tangent vector is `0`. -/
theorem metric_inner_eq_zero_of_fin_zero {N : Type*} [TopologicalSpace N] [ChartedSpace ℝ⁰ N]
    [IsManifold 𝓘(ℝ, ℝ⁰) ∞ N] (G : SmoothRiemannianMetric 𝓘(ℝ, ℝ⁰) N) (x : N)
    (v w : TangentSpace 𝓘(ℝ, ℝ⁰) x) : G.inner x v w = 0 := by
  have : Subsingleton (TangentSpace 𝓘(ℝ, ℝ⁰) x) := inferInstanceAs (Subsingleton ℝ⁰)
  rw [Subsingleton.elim v 0, map_zero, zero_apply]

/-- **A metric on a manifold modelled on `ℝ⁰`, constant in time, is a Ricci flow on `ℝ`**: the
Ricci tensor vanishes since every tangent vector is `0`, so `∂_t g = 0 = -2 Ric`. -/
theorem isRicciFlowOn_const_of_fin_zero {N : Type*} [TopologicalSpace N] [ChartedSpace ℝ⁰ N]
    [IsManifold 𝓘(ℝ, ℝ⁰) ∞ N] [T2Space N]
    (G : SmoothRiemannianMetric 𝓘(ℝ, ℝ⁰) N) : IsRicciFlowOn (fun _ => G) univ :=
  isRicciFlowOn_of_isOpen isOpen_univ ordConnected_univ
    (fun _ _ _ _ _ => metricFamilySmoothOn_stationary _ _) fun t _ x v w => by
      have : Subsingleton (TangentSpace 𝓘(ℝ, ℝ⁰) x) := inferInstanceAs (Subsingleton ℝ⁰)
      have h0 : -2 * ricciTensor (I := 𝓘(ℝ, ℝ⁰)) G x v w = 0 := by
        rw [Subsingleton.elim v 0]
        simp
      exact h0 ▸ hasDerivAt_const t _

/-- The identity of `ℝ⁰` onto the connected component of `0`, as a partial diffeomorphism. -/
def pointChart : PartialDiffeomorph 𝓘(ℝ, ℝ⁰) 𝓘(ℝ, ℝ⁰) ℝ⁰
    (connectedComponentOpen (I := 𝓘(ℝ, ℝ⁰)) (0 : ℝ⁰)) ∞ where
  toFun _ := connectedComponentPoint (I := 𝓘(ℝ, ℝ⁰)) 0
  invFun _ := 0
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := contMDiffOn_const
  contMDiffOn_invFun := contMDiffOn_const

/-- **The constant sequence of the static point `ℝ⁰` is a local flow limit of itself**, on the
window `[-3, 1]` (convergence on `[-1, 1]`), with capture radius and ball radius `1`: the limit
manifold is `ℝ⁰`, the domain is all of it, and every chart is the identity. -/
def pointLimit : LocalFlowLimit (M := fun _ : ℕ => ℝ⁰) (fun _ _ => euclideanMetric)
    (fun _ => (0 : ℝ⁰)) (show (-3 : ℝ) < 1 by norm_num) 1 1 where
  sub := id
  strictMono_sub := strictMono_id
  Q := ℝ⁰
  metric := euclideanMetric
  domain := ⊤
  center := 0
  chart _ := pointChart
  isCompact_closure_domain := Set.subsingleton_of_subsingleton.isCompact
  center_mem := mem_univ _
  closure_subset_source _ := subset_univ _
  chart_center _ := rfl
  closedBall_subset _ _ _ := ⟨connectedComponentPoint (I := 𝓘(ℝ, ℝ⁰)) 0,
    ⟨0, mem_univ _, rfl⟩, Subsingleton.elim _ _⟩
  image_subset _ z _ := by
    change riemannianEDistOf _ (0 : ℝ⁰) z ≤ _
    rw [Subsingleton.elim z 0, riemannianEDistOf_self]
    exact zero_le
  pullback _ _ := (euclideanMetric (E := ℝ⁰)).restrictOpen ⊤
  pullback_inner _ _ _ _ _ := by
    rw [metric_inner_eq_zero_of_fin_zero, metric_inner_eq_zero_of_fin_zero]
  limit _ := (euclideanMetric (E := ℝ⁰)).restrictOpen ⊤
  limit_terminal := rfl
  isSolutionOn_limit :=
    (isRicciFlowOn_const_of_fin_zero _).isSolutionOn_closed (by norm_num) (subset_univ _)
  tendsto _ _ _ _ hε := ⟨0, fun _ _ _ _ => (metricDerivNormSupOn_self _ _ _ _).trans_lt hε⟩

/-- The limit domain of `pointLimit` is a point. -/
instance : Subsingleton pointLimit.domain :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (α := ℝ⁰) a.1 b.1)⟩

/-! ### The realization -/

/-- **A realization of `pointLimit` in the constant one-point sequence**, along the identity
subsequence, on the window `(-1/2, 1/2)` around `t(x_∞) = 0`, with the identity charts
`onePointChart`, `E_∞ = ∅` and radius `ρ₀ = 1`. -/
def pointRealization :
    Realization (fun _ : Option ℕ => pointPair) pointCorrespondence univ 0 pointLimit (fun _ => 0)
      basePoint (fun _ => basePoint) where
  idx := id
  strictMono_idx := strictMono_id
  converges := basePoint_converges
  E := ∅
  volume_E := measure_empty
  timewise t₀ _ _ hρ := by
    have h : Setting (fun _ : Option ℕ => pointPair) pointCorrespondence (univ ∪ {t₀}) 0 := by
      rw [univ_union]
      exact pointPair_setting
    exact h.comp_strictMono (strictMono_id.comp hρ)
  lo := -1 / 2
  hi := 1 / 2
  time_mem := show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num
  below_top := ⟨1, mem_univ 1, by norm_num⟩
  times_none := subset_univ _
  times_some _ := subset_univ _
  window _ w hw := by
    simp only [mem_Ioo] at hw ⊢
    constructor <;> linarith [hw.1, hw.2]
  base_time _ := rfl
  space := univ
  isOpen_space := isOpen_univ
  isCompact_closure_space := Set.subsingleton_of_subsingleton.isCompact
  center_mem_space := mem_univ _
  chart _ := onePointChart
  window_openTimes _ _ _ := ⟨mem_univ _, univ_mem⟩
  toCarrier _ _ := (0 : ℝ⁰)
  injective_toCarrier _ := Function.injective_of_subsingleton _
  base _ := ⟨mem_univ _, rfl⟩
  dist_le _ _ _ _ _ := (riemannianEDistOf_self _ _).trans_le zero_le
  ρ₀ := 1
  ρ₀_pos := one_pos
  room _ _ _ p _ := ⟨Set.Subsingleton.isCompact fun a _ b _ => Subsingleton.elim (α := ℝ⁰) a b,
    fun z _ => ⟨p, Subsingleton.elim (α := ℝ⁰) _ _, by
      have hz : z = (0 : ℝ⁰) := Subsingleton.elim (α := ℝ⁰) _ _
      subst hz
      rw [riemannianEDistOf_self]
      exact (riemannianEDistOf_self _ _).symm⟩⟩
  curvature _ _ _ _ _ _ _ _ z _ :=
    (curvDerivNorm_eq_zero_of_finrank_le_one _
      (by rw [finrank_euclideanSpace_fin]; exact zero_le_one) 0 z.2).le.trans (by norm_num)

/-- **The good times of `pointRealization` are dense in its window** (`E_∞ = ∅` and every flow is
intrinsic): there is a countable dense set of good times, and `0` is approximated by good times. -/
theorem pointRealization_exists_isGoodTime :
    ∃ Q : Set ℝ, Q.Countable ∧ (∀ w ∈ Q, pointRealization.IsGoodTime w) ∧
      Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ closure Q ∧ Q.Nonempty := by
  obtain ⟨Q, hQc, hQ, hdense⟩ := pointRealization.exists_countable_dense_isGoodTime
  refine ⟨Q, hQc, hQ, hdense, ?_⟩
  by_contra hQe
  rw [not_nonempty_iff_eq_empty] at hQe
  have h0 := hdense (show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num)
  rw [hQe, closure_empty] at h0
  exact h0

/-- The non-good times of `pointRealization` are null (`Realization.volume_not_isGoodTime`). -/
theorem pointRealization_volume_not_isGoodTime :
    volume {w ∈ Ioo (-1 / 2 : ℝ) (1 / 2) | ¬ pointRealization.IsGoodTime w} = 0 :=
  pointRealization.volume_not_isGoodTime

/-- The window of `pointRealization`, re-centred at `t(x_∞) = 0`, lies in the convergence window
`[-1, 1]` of `pointLimit` (`Realization.sub_time_mem_Icc`). -/
theorem pointRealization_sub_time_mem_Icc {w : ℝ} (hw : w ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    w - 0 ∈ Icc ((-3 + 1) / 2 : ℝ) 1 :=
  pointRealization.sub_time_mem_Icc hw

/-- The restriction of `pointRealization` along the shift `k ↦ k + 1` has the shifted subsequence
(`Realization.restrict`). -/
theorem pointRealization_restrict_idx (k : ℕ) :
    (pointRealization.restrict (· + 1) (strictMono_id.add_const 1)).idx k = k + 1 :=
  pointRealization.restrict_idx _ k

/-! ### The subsequence and window lemmas -/

/-- `Setting.exists_timewise` for the constant one-point sequence: a time-wise subsequence and a
null set, and the standing assumptions along every further subsequence. -/
theorem pointPair_exists_timewise :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ E : Set ℝ, volume E = 0 ∧ ∀ t₀ ∈ (univ : Set ℝ) \ E,
      Setting (fun _ : Option ℕ => pointPair) (pointCorrespondence.reindex (Option.map κ))
        (univ ∪ {t₀}) 0 := by
  obtain ⟨κ, hκ, E, hE, h⟩ := pointPair_setting.exists_timewise strictMono_id
  exact ⟨κ, hκ, E, hE, fun t₀ ht₀ => h t₀ ht₀ id strictMono_id⟩

/-- `Setting.exists_window` for the constant one-point sequence at `T = 0`, `τ_i = 0`: a window
of length at most `1` around `0`, eventually within `1` of every `τ_i`. -/
theorem pointPair_exists_window :
    ∃ lo hi : ℝ, (0 : ℝ) ∈ Ioo lo hi ∧ hi - lo ≤ 1 ∧ ∀ w ∈ Icc lo hi, |w| < 1 := by
  obtain ⟨lo, hi, h0, hlen, -, -, hev⟩ := pointPair_setting.exists_window (τ := fun _ => 0)
    (mem_univ (0 : ℝ)) ⟨1, mem_univ _, one_pos⟩ tendsto_const_nhds one_pos
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨lo, hi, h0, hlen, fun w hw => by simpa using hn.2 w hw⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
