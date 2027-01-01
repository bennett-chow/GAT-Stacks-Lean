/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionCore
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPair
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence

/-!
# Theorem 9.24, lane B6: one stage up to the vanishing time (V, Rm, the death of `x_∞`, B6a)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6197–6290, the step
l.6264–6273. Lane B6 (with B6a), checkpoint B6-4, first file (PLAN §1.4, §2.4; the related development review notes).

## Main results

- `RicciFlowSpacetime.SurvivesTo.trans`, `RicciFlowSpacetime.exists_lt_of_mem_sliceBall`.
- `not_mem_survivalTimes_of_supTendstoZero` (GAP-A): `sup_{B(x, D′)(t)} v^∞ → 0` as `t ↗ T`, `T`
  non-terminal, kills every worldline from `B(x, D′)` at `T` (0a and continuity of `v^∞`).
- `ParabolicStage.supTendstoZero_of_vanishingTime` (B6.V, TeX l.6266–6268) and
  `ParabolicStage.rmBoundedOn_of_unscathed` (B6.Rm, TeX l.6203): B6.C, then `claim9241_ab` on the
  own stage of `St.reindex (φ ∘ ψ)` (R-AIR24 A3); V by Claim (a) and the tube lemma for `v′`; Rm by
  the `C²` limit of `hP`'s bound and the chartwise isometry, with equal dimensions (B6-1).
- `mem_smoothSet_of_parabolicBounds`: `x_∞ ∈ R*` of the original sequence (Q5).
- `ParabolicStage.vanishingTime_eq_min_unscathedTime` (**B6a**, plan F1): every vanishing time
  `T_s ≤ b` of every stage is `min(b, T*)`, `T* = unscathedTime` (B6-1); so `unscathedTime` is the
  paper's `T*` (TeX l.6265) on every stage whose vanishing time is below its top, and B6.S
  (`exists_stage_gt_unscathedTime`) gives such a stage, under its hypotheses (Theorem 9.24's
  setting), when `T* < T⁺` and `t(x_∞) + T*` is below a time of `I^∞` (review R-AIR30 A2).
  `ParabolicStage.exists_density_limit_unscathedTime`
  packages a stage read at `min(b, T*)`.

## Labels

Every declaration is **P**. No D, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

/-! ## Spacetime helpers -/

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

/-- **Survival composes** (journal Definition 9.3): if `x(t₁) = w` and `w(t₂) = w′`, then
`x(t₂) = w′` (the survival map of `w` is a worldline on its interval of survival times). -/
theorem SurvivesTo.trans {x w w' : 𝓜} {t₁ t₂ : ℝ} (h₁ : 𝓢.SurvivesTo x t₁ w)
    (h₂ : 𝓢.SurvivesTo w t₂ w') : 𝓢.SurvivesTo x t₂ w' := by
  have hw : 𝓢.time w = t₁ := h₁.time_eq
  have hx : 𝓢.SurvivesTo w (𝓢.time x) x := by
    obtain ⟨γ, hγ, hγx, hγw⟩ := h₁
    exact ⟨γ, by rw [hw, uIcc_comm]; exact hγ, by rw [hw]; exact hγw, hγx⟩
  exact ⟨𝓢.survivalPoint w, isWorldlineOn_survivalPoint
    ((𝓢.ordConnected_survivalTimes w).uIcc_subset hx.mem_survivalTimes h₂.mem_survivalTimes),
    hx.survivalPoint_eq, h₂.survivalPoint_eq⟩

/-- A point of the slice ball `B(x, D)` lies in a smaller slice ball `B(x, D₁)`, `0 < D₁ < D`
(journal Definition 9.2; the slice ball is open in the radius). -/
theorem exists_lt_of_mem_sliceBall {x y : 𝓜} {D : ℝ} (hy : y ∈ 𝓢.sliceBall x D) :
    ∃ D₁ < D, 0 < D₁ ∧ y ∈ 𝓢.sliceBall x D₁ := by
  obtain ⟨c, hc1, hc2⟩ := exists_between hy.2
  have hct : c ≠ ⊤ := ne_top_of_lt hc2
  refine ⟨c.toReal, ENNReal.toReal_lt_of_lt_ofReal hc2,
    ENNReal.toReal_pos (lt_of_le_of_lt zero_le hc1).ne' hct, hy.1, ?_⟩
  rwa [ENNReal.ofReal_toReal hct]

/-- **Unions over smaller radii and backward times**: if every `P°(x; D₁, -T₁⁻, T)`, `D₁ < D`,
`T₁⁻ < T⁻`, with room below in `I`, is unscathed, so is `P°(x; D, -T⁻, T)` (`I` left-open). -/
private theorem isOpenUnscathed_of_forall {x : 𝓜} {D Tm T : ℝ}
    (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t) (hD : 0 < D) (hTm : 0 < Tm)
    (h : ∀ D₁ ∈ Ioo 0 D, ∀ T₁m ∈ Ioo 0 Tm, (∃ s ∈ I, s < 𝓢.time x - T₁m) →
      𝓢.IsOpenUnscathed x D₁ T₁m T) :
    𝓢.IsOpenUnscathed x D Tm T := by
  have key : ∀ s ∈ I, s ≤ 𝓢.time x → 𝓢.time x - Tm < s → ∀ D₁ ∈ Ioo 0 D,
      ∃ T₁m, 𝓢.IsOpenUnscathed x D₁ T₁m T ∧ 𝓢.time x - T₁m < s := by
    intro s hs hsx hsm D₁ hD₁
    obtain ⟨s₀, hs₀, hs₀s⟩ := hleft s hs
    obtain ⟨T₁m, hT₁, hT₂⟩ := exists_between (max_lt (lt_min hTm (by linarith))
      (lt_min (by linarith) (by linarith)) : max 0 (𝓢.time x - s) < min Tm (𝓢.time x - s₀))
    have h2 := le_max_left 0 (𝓢.time x - s)
    have h3 := le_max_right 0 (𝓢.time x - s)
    have h4 := min_le_left Tm (𝓢.time x - s₀)
    have h5 := min_le_right Tm (𝓢.time x - s₀)
    exact ⟨T₁m, h D₁ hD₁ T₁m ⟨by linarith, by linarith⟩ ⟨s₀, hs₀, by linarith⟩, by linarith⟩
  refine ⟨fun D' hD' => ?_, fun y hy s hs => ?_⟩
  · obtain ⟨T₁m, hU, -⟩ := key _ (𝓢.time_mem x) le_rfl (by linarith)
      (max ((D' + D) / 2) (D / 2)) ⟨lt_max_of_lt_right (by linarith),
        max_lt (by linarith) (by linarith)⟩
    exact hU.1 D' (lt_max_of_lt_left (by linarith))
  · obtain ⟨D₁, hD₁, hD₁0, hy₁⟩ := exists_lt_of_mem_sliceBall hy
    rcases le_total s (𝓢.time x) with hsx | hsx
    · obtain ⟨T₁m, hU, hT⟩ := key s hs.2 hsx hs.1.1 D₁ ⟨hD₁0, hD₁⟩
      exact hU.2 y hy₁ ⟨⟨hT, hs.1.2⟩, hs.2⟩
    · obtain ⟨T₁m, hU, hT⟩ := key _ (𝓢.time_mem x) le_rfl (by linarith [hs.1.1]) D₁
        ⟨hD₁0, hD₁⟩
      exact hU.2 y hy₁ ⟨⟨by linarith, hs.1.2⟩, hs.2⟩

end RicciFlow.Geometry.RicciFlowSpacetime

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

/-! ## Curvature through an isometric map of equal dimension -/

/-- **`|Rm|` is natural under an isometric `C^∞` map of equal dimension** (the inverse function
theorem and DG's `curvDerivNorm_eq_of_local_pullback`). -/
private theorem curvDerivNorm_eq_of_isometry {m n : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [T2Space N] (g : SmoothRiemannianMetric (𝓡 m) M) (h : SmoothRiemannianMetric (𝓡 n) N)
    (hnm : n = m) {ι : M → N} {W : Set M} (hW : IsOpen W) (hι : ContMDiffOn (𝓡 m) (𝓡 n) ∞ ι W)
    (hmetric : ∀ y ∈ W, ∀ e₁ e₂ : TangentSpace (𝓡 m) y,
      h.inner (ι y) (mfderiv (𝓡 m) (𝓡 n) ι y e₁) (mfderiv (𝓡 m) (𝓡 n) ι y e₂) =
        g.inner y e₁ e₂) {y : M} (hy : y ∈ W) :
    curvDerivNorm 0 h (ι y) = curvDerivNorm 0 g y := by
  subst hnm
  have hLD : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ ι W := by
    refine hι.isLocalDiffeomorphOn_of_isInvertible_mfderiv hW (by simp) fun y hy => ?_
    have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) ι y) :=
      (injective_iff_map_eq_zero _).2 fun e he => by
        by_contra hne
        have h0 := hmetric y hy e e
        rw [he, map_zero] at h0
        exact (g.pos y e hne).ne h0
    exact ⟨(LinearMap.linearEquivOfInjective (mfderiv (𝓡 n) (𝓡 n) ι y).toLinearMap hinj
      rfl).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨Φ, hyΦ, hιΦ⟩ := hLD ⟨y, hy⟩
  let U : TopologicalSpace.Opens M := ⟨Φ.source ∩ W, Φ.open_source.inter hW⟩
  have key := curvDerivNorm_eq_of_local_pullback g h Φ U inter_subset_left
    (fun x hx v w => by
      have e1 : (Φ : M → N) x = ι x := (hιΦ hx.1).symm
      have e2 : mfderiv (𝓡 n) (𝓡 n) (Φ : M → N) x = mfderiv (𝓡 n) (𝓡 n) ι x :=
        Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem
          (Φ.open_source.mem_nhds hx.1) fun z hz => (hιΦ hz).symm)
      rw [e2, e1]
      exact (hmetric x hx.2 v w).symm) 0 ⟨y, hyΦ, hy⟩
  rw [hιΦ hyΦ]
  exact key.symm

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- The first two clauses of the hypothesis `hP` of Theorem 9.24 (unscathed, `|Rm| ≤ C`). -/
theorem eventually_isOpenUnscathed_rmBoundedOn {Cc c : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D) :
    ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc :=
  hP.mono fun _ ⟨h, h1, h2, _⟩ => ⟨h, h1, h2⟩

/-- The centre of a stage lies in its limit balls of positive radius (generic stage). -/
private theorem ParabolicStage.center_mem_ball
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {r' : ℝ} (hr' : 0 < r') :
    (⟨St.center, St.center_mem⟩ : St.domain) ∈
      riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r' := by
  simp only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.2 hr'

/-! ## GAP-A: the sup clause kills the worldlines -/

/-- **GAP-A: `sup v^∞ → 0` kills the worldlines** (TeX l.6266–6268, "(a) follows"). If
`sup_{B(x, D′)(t)} v^∞ → 0` as `t ↗ T`, `T` below a time of `I^∞`, no point `z = y(t′)`,
`y ∈ B(x, D′)`, `t′ < T`, survives until `T`: `v^∞(z(T)) > 0` (0a) and `v^∞` is continuous along
the worldline at `z(T)` (`RegularChart.continuousAt_pullFun_nonterminalDensity`). -/
theorem not_mem_survivalTimes_of_supTendstoZero {H : ℝ≥0} (hS : Setting P C J H)
    {x : (P none).flow.regularPart} {D' T : ℝ}
    (hsup : (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall x D') T
      (fun z => nonterminalDensity (hI none) (P none).conjugate z.1))
    (hT : ∃ s ∈ I none, T < s) {y : (P none).flow.regularPart}
    (hy : y ∈ (regularSpacetime hI hIn hcompat none).sliceBall x D') {t' : ℝ} (ht' : t' < T)
    {z : (P none).flow.regularPart}
    (hyz : (regularSpacetime hI hIn hcompat none).SurvivesTo y t' z) :
    T ∉ (regularSpacetime hI hIn hcompat none).survivalTimes z := by
  rintro ⟨w, γ, hγ, hγz, hγw⟩
  have hzt : (regularSpacetime hI hIn hcompat none).time z = t' := hyz.time_eq
  obtain ⟨s, hs, hTs⟩ := hT
  have hsP := hS.fullyDefined none hs
  have ht'P : t' ∈ (P none).times := hyz.mem_interval
  obtain ⟨_, ⟨ψ, rfl⟩, q, hq⟩ := hγ T right_mem_uIcc
  obtain ⟨hT', hγT⟩ := hq.self_of_nhdsWithin right_mem_uIcc
  have hwq : (w : (P none).flow.SpaceTime) = ψ.toSpaceTime (q, ⟨T, hT'.1⟩) := by
    rw [← hγw, hγT]; rfl
  have hwt : ((w : (P none).flow.SpaceTime).time : ℝ) = T := by rw [hwq]; rfl
  have hvw : 0 < nonterminalDensity (hI none) (P none).conjugate w.1 :=
    nonterminalDensity_pos_of_mem_regularPart (P none) (hI none) w.2 ⟨t', ht'P, hwt ▸ ht'⟩
      ⟨s, hsP, hwt ▸ hTs⟩
  have hint : T ∈ interior ψ.times := ψ.mem_interior_times_of_mem_openTimes (hI none) ht'P hsP
    ht' hTs hT'
  have hc : Tendsto (fun r => pullFun ψ id (nonterminalDensity (hI none) (P none).conjugate)
      (r, q)) (𝓝 T) (𝓝 (nonterminalDensity (hI none) (P none).conjugate w.1)) := by
    have h : ContinuousAt (fun r : ℝ => pullFun ψ id
        (nonterminalDensity (hI none) (P none).conjugate) (r, q)) T :=
      (RegularChart.continuousAt_pullFun_nonterminalDensity (hI none) (P none).conjugate ψ
        (z := (T, q)) hint).comp (f := fun r : ℝ => (r, q))
        (Continuous.prodMk_left q).continuousAt
    have e : pullFun ψ id (nonterminalDensity (hI none) (P none).conjugate) (T, q) =
        nonterminalDensity (hI none) (P none).conjugate w.1 := by
      rw [hwq]; exact dite_eq_left hT'.1
    exact e ▸ h.tendsto
  obtain ⟨δ, hδ, hδv⟩ := hsup _ (half_pos hvw)
  have hq' := eventually_nhdsWithin_iff.1 hq
  have hI' : ∀ᶠ r in 𝓝[<] T, r ∈ Ioo (max t' (T - δ)) T :=
    Ioo_mem_nhdsLT (max_lt ht' (by linarith))
  obtain ⟨r, hrI, hrq, hrc⟩ := (hI'.and
    ((hq'.and (hc.eventually (lt_mem_nhds (half_lt_self hvw)))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨hr1, hr2⟩ := max_lt_iff.1 hrI.1
  have hrz : r ∈ uIcc ((regularSpacetime hI hIn hcompat none).time z) T := by
    rw [hzt, uIcc_of_le ht'.le]; exact ⟨by linarith [hrI.1], hrI.2.le⟩
  obtain ⟨hr, hγr⟩ := hrq hrz
  have hsv : (regularSpacetime hI hIn hcompat none).SurvivesTo y r (γ r) :=
    hyz.trans ⟨γ, hγ.mono (uIcc_subset_uIcc left_mem_uIcc hrz), hγz, rfl⟩
  have hlt := hδv r ⟨by linarith [hrI.1], hrI.2⟩ y hy (γ r) hsv
  have e : pullFun ψ id (nonterminalDensity (hI none) (P none).conjugate) (r, q) =
      nonterminalDensity (hI none) (P none).conjugate (γ r).1 := by
    rw [hγr]; exact dite_eq_left hr.1
  rw [e] at hrc
  exact absurd hlt (not_lt.2 hrc.le)

/-! ## B6.V and B6.Rm on one stage -/

/-- **B6.V: `sup_{B(x_∞, D′)(t)} v^∞ → 0` at a stage's vanishing time** (TeX l.6266–6268): if
`v′ > 0` on `(a, T_s) × B(x′, r′)`, `v′ = 0` on `[T_s, b) × B(x′, r′)`, `0 < T_s < b`, `D′ < r′`.
B6.C at `D₂ ∈ (D′, r′)`, Claim (a) on the own stage (`v^∞ = v′ ∘ X⁻¹`), and the tube lemma. -/
theorem ParabolicStage.supTendstoZero_of_vanishingTime {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    (ha0 : a < 0) (hb0 : 0 < b)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × St.domain → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ))
    (hlim : ∀ κ : ℕ → ℕ, StrictMono κ → TendstoLocallyUniformlyOn
      (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
        (nonterminalDensity (hI (some (St.sub (φ (κ k))))) (P (some (St.sub (φ (κ k))))).conjugate)
        (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ))
    {r' Ts : ℝ} (hr' : r' < r) (hTs0 : 0 < Ts) (hTsb : Ts < b)
    (hpos : ∀ σ ∈ Ioo a Ts, ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
      0 < v (σ, y))
    (hzero : ∀ σ ∈ Ioo a b, Ts ≤ σ →
      ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r', v (σ, y) = 0)
    {D' : ℝ} (hD' : D' < r') :
    (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, hx⟩ D') ((xInf.time : ℝ) + Ts)
      (fun z => nonterminalDensity (hI none) (P none).conjugate z.1) := by
  intro ε hε
  rcases le_or_gt D' 0 with hD'0 | hD'0
  · exact ⟨1, one_pos, fun _ _ y hy => absurd (hy.2.trans_eq (ENNReal.ofReal_eq_zero.2 hD'0))
      ENNReal.not_lt_zero⟩
  obtain ⟨ψ, hψ, hU, hR⟩ := St.exists_unscathed_of_pos hS hconv hx hP ha0 hb0 ha hb hφ hv hlim
    hr' hTs0 hTsb.le hpos (D₁ := (D' + r') / 2) (T₁m := -a / 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hθ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  obtain ⟨s₀, hs₀, hs₀a⟩ := ha
  obtain ⟨s₁, hs₁, hs₁b⟩ := hb
  obtain ⟨-, -, X, -, -, himage, hiso, -, hacl⟩ := ParabolicStage.claim9241_ab
    (hS.comp_strictMono (St.strictMono_sub.comp hθ))
    ((St.reindex (φ ∘ ψ) hθ).ownStage_pointConvergesWithin hconv)
    (St.reindex (φ ∘ ψ) hθ).ownStage strictMono_id hx (by linarith) (by linarith) hTs0
    (by linarith) (by linarith) hTsb.le ⟨s₀, hs₀, by linarith⟩ ⟨s₁, hs₁, by linarith⟩ hU hR
  have hK := (St.ball ((D' + r') / 2) (by linarith)).1
  have hKr : closure (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ ((D' + r') / 2)) ⊆
      riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r' :=
    (closure_minimal (fun _ hy => le_of_lt hy)
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)).trans fun _ hy =>
        lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hev : ∀ y ∈ closure (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩
      ((D' + r') / 2)), ∀ᶠ q : ℝ × St.domain in 𝓝 (Ts, y), v (q.1, q.2) < ε := fun y hy => by
    have hc : ContinuousAt v (Ts, y) := hv.continuousOn.continuousAt
      (prod_mem_nhds (Ioo_mem_nhds (by linarith) hTsb) univ_mem)
    have h0 : v (Ts, y) = 0 := hzero Ts ⟨by linarith, hTsb⟩ le_rfl y (hKr hy)
    exact hc.eventually (Iio_mem_nhds (h0 ▸ hε))
  obtain ⟨ε₀, hε₀, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hK.eventually_forall_of_forall_eventually
      (P := fun σ y => v (σ, y) < ε) hev)
  have hm1 := min_le_left ε₀ (Ts - a / 2)
  have hm2 := min_le_right ε₀ (Ts - a / 2)
  refine ⟨min ε₀ (Ts - a / 2), lt_min hε₀ (by linarith), fun t ht y hy w hyw => ?_⟩
  have htw : ((w : (P none).flow.SpaceTime).time : ℝ) = t := hyw.time_eq
  have hw : w ∈ (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
      ((D' + r') / 2) (-a / 2) Ts :=
    ⟨(regularSpacetime hI hIn hcompat none).mem_parabolicNbhd.2
      ⟨y, (regularSpacetime hI hIn hcompat none).sliceBall_mono _ (by linarith) hy, t,
      (show t ∈ Icc ((xInf.time : ℝ) - -a / 2) ((xInf.time : ℝ) + Ts) from
        ⟨by linarith [ht.1], ht.2.le⟩), hyw⟩,
      (show ((w : (P none).flow.SpaceTime).time : ℝ) ∈
          Ioo ((xInf.time : ℝ) - -a / 2) ((xInf.time : ℝ) + Ts) by
        rw [htw]; exact ⟨by linarith [ht.1], ht.2⟩)⟩
  obtain ⟨p, hp, hXp⟩ := himage.symm.subset ⟨w, hw, rfl⟩
  obtain ⟨φc, W, -, hpW, -, δ, hδ, -, χ, -, hX⟩ := hiso p hp
  obtain ⟨hσ, hXW⟩ := hX p.1 ⟨by linarith, by linarith⟩
  have hpt : (xInf.time : ℝ) + p.1 = t :=
    (congrArg (fun q : (P none).flow.SpaceTime => (q.time : ℝ))
      ((hXW p.2 hpW).1.symm.trans hXp)).trans htw
  have hvp := hacl v (hlim ψ hψ) p hp
  rw [hXp] at hvp
  change nonterminalDensity (hI none) (P none).conjugate w.1 < ε
  rw [show nonterminalDensity (hI none) (P none).conjugate w.1 = v p from hvp.symm]
  exact hball (show dist p.1 Ts < ε₀ by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) p.2 (subset_closure hp.2)

/-- **B6.Rm: `|Rm| ≤ C` on `P°` in `R^∞`** (TeX l.6203; R-B1R A3). Under `claim9241_ab`'s `hU`,
`hR` (`hR` in `R*` along `St.sub ∘ ψ`), each point of `P°(x_∞; D₁, -T₁⁻, T₁⁺)` is
`φ(χ y, t(x_∞) + σ)`, `χ` isometric for `g′_σ` of equal dimension (B6-1), and `|Rm_{g′_σ}| ≤ C`
(the limit of `hP`'s bound). -/
theorem ParabolicStage.rmBoundedOn_of_unscathed {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {D₁ T₁m T₁p : ℝ} (hD₁ : 0 < D₁) (hT₁m : 0 < T₁m)
    (hT₁p : 0 < T₁p) (hD₁r : D₁ ≤ r) (haT : a ≤ -T₁m) (hbT : T₁p ≤ b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) - T₁m)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + T₁p ≤ s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₁ T₁m T₁p)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
        D₁ T₁m T₁p ⊆
      smoothSet (P := fun o => P (o.map (St.sub ∘ ψ))) (C.reindex (Option.map (St.sub ∘ ψ))) J
        (fun o => hI (o.map (St.sub ∘ ψ))) (fun o => hIn (o.map (St.sub ∘ ψ)))
        (fun o => hcompat (o.map (St.sub ∘ ψ)))) :
    (regularSpacetime hI hIn hcompat none).RmBoundedOn
      ((regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩ D₁ T₁m T₁p) Cc := by
  -- `|Rm_{g′_σ}| ≤ C` on `[a, b] × domain`: the `C²` limit of `hP`'s bound through `ψ′_k`
  have hcurv : ∀ σ ∈ Icc a b, ∀ y, curvDerivNorm 0 (St.limit σ) y ≤ Cc := fun σ hσ y => by
    have hc : MetricCPConvergenceOn {y} 2 (fun k => localPullMetric
        ((St.chart k).metric (((xs (St.sub k)).time : ℝ) + σ)) (St.toCarrier k)
        (St.isLocalDiffeomorph k)) (St.limit σ) (St.limit σ) := fun ε hε =>
      eventually_atTop.1 ((St.metric_tendsto {y} isCompact_singleton 2 ε hε).mono
        fun _ hk => hk σ hσ)
    refine le_of_tendsto (hc.tendsto_curvDerivNorm_zero isCompact_singleton rfl) ?_
    filter_upwards [St.strictMono_sub.tendsto_atTop.eventually hP] with k hk
    obtain ⟨h, -, hRm⟩ := hk
    change curvDerivNorm 0 (localPullMetric _ _ _) y ≤ Cc
    rw [curvDerivNorm_localPullMetric]
    obtain ⟨w, hw, hwe⟩ := St.image_subset k y σ (St.times_mem k σ hσ) hσ
    have ho : ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).openTimes :=
      (St.chart k).mem_openTimes_of_isRegularPoint (St.toCarrier k y, ⟨_, St.times_mem k σ hσ⟩)
        (by rw [← hwe]; exact w.2)
    have e : (St.chart k).toRegularPartChart (St.toCarrier k y, ⟨_, ho⟩) = w := Subtype.ext hwe.symm
    exact hRm _ ⟨St.chart k, rfl⟩ (St.toCarrier k y, ⟨_, ho⟩) (by rw [e]; exact hw)
  have hS' := hS.comp_strictMono (St.strictMono_sub.comp hψ)
  obtain ⟨κ, hκ, X, -, -, himage, hiso, hbcl, -⟩ := ParabolicStage.claim9241_ab hS'
    ((St.reindex ψ hψ).ownStage_pointConvergesWithin hconv) (St.reindex ψ hψ).ownStage
    strictMono_id hx hD₁ hT₁m hT₁p hD₁r haT hbT hbot htop hU hR
  rintro _ ⟨θ, rfl⟩ q hq
  obtain ⟨p, hp, hXp⟩ := himage.symm.subset ⟨_, hq, rfl⟩
  obtain ⟨φc, W, hW, hpW, -, δ, hδ, -, χ, hχ, hX⟩ := hiso p hp
  obtain ⟨hσ, hXW⟩ := hX p.1 ⟨by linarith, by linarith⟩
  have heq : X p = φc.toSpaceTime (χ p.2, ⟨_, hσ⟩) := (hXW p.2 hpW).1
  obtain ⟨s, hs, hsT⟩ := htop
  have hdim : φc.dim = St.dim := (St.reindex ψ hψ).ownStage.dim_eq_of_pointConvergesWithin hS' hκ
    (⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ : p.1 ∈ Ioo a b)
    (smoothSet_subset_comp_strictMono ((St.reindex ψ hψ).ownStage.strictMono_sub.comp hκ)
      (show X p ∈ smoothSet (P := fun o => P (o.map (St.sub ∘ ψ)))
        (C.reindex (Option.map (St.sub ∘ ψ))) J (fun o => hI (o.map (St.sub ∘ ψ)))
        (fun o => hIn (o.map (St.sub ∘ ψ))) (fun o => hcompat (o.map (St.sub ∘ ψ))) by
        rw [hXp]; exact hR ⟨_, hq, rfl⟩))
    ⟨s, hs, by rw [heq]; change (xInf.time : ℝ) + p.1 < s; linarith [hp.1.2]⟩ (hbcl p hp) φc
    (χ p.2) ⟨_, hσ⟩ heq.symm
  have hpt : φc.toSpaceTime (χ p.2, ⟨_, hσ⟩) = (θ.toRegularPartChart q : (P none).flow.SpaceTime) :=
    heq.symm.trans hXp
  refine RegularChart.rmBoundedOn_of_curvDerivNorm_le (hI none) (hIn none) (hcompat none) φc
    {θ.toRegularPartChart q} (fun _ hy => ⟨(χ p.2, ⟨_, hσ⟩),
      φc.mem_openTimes_of_isRegularPoint _ (by rw [hpt]; exact (θ.toRegularPartChart q).2),
      by rw [mem_singleton_iff.1 hy]; exact hpt, ?_⟩) _ ⟨θ, rfl⟩ q rfl
  rw [curvDerivNorm_eq_of_isometry (St.limit p.1) (φc.metric _) hdim hW hχ
    (fun y hy => (hXW y hy).2) hpW]
  exact hcurv p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2

/-! ## `x_∞ ∈ R*` of the original sequence -/

/-- The stage points at `(0, x′)` are the points `x_{sub k}`. -/
private theorem ParabolicStage.toSpaceTime_center_add_zero
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (k : ℕ)
    (h : ((xs (St.sub k)).time : ℝ) + 0 ∈ (St.chart k).times) :
    (St.chart k).toSpaceTime (St.toCarrier k ⟨St.center, St.center_mem⟩, ⟨_, h⟩) =
      xs (St.sub k) := by
  have h' : ((xs (St.sub k)).time : ℝ) ∈ (St.chart k).times := by simpa using h
  refine Eq.trans ?_ (St.center_eq k h')
  exact congrArg (fun u : (St.chart k).times =>
    (St.chart k).toSpaceTime (St.toCarrier k ⟨St.center, St.center_mem⟩, u))
    (Subtype.ext (add_zero _))

/-- **`x_∞ ∈ R*` of the original sequence** (TeX l.6201; the lead's Q5):
`isSmoothAt_of_forall_subseq_eventually` with the points `x_i` and B6-2's W1 scale `ρ` of a window
fixed before the subsequence `σ`; along `σ`, a stage of the `σ`-setting gives the clauses at its
centre (`eventually_regularClauses`, `exists_le_regularBallVolume`). -/
theorem mem_smoothSet_of_parabolicBounds {H : ℝ≥0} (hS : Setting P C J H)
    {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) < s) {Cc c : ℝ}
    (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D) :
    xInf ∈ smoothSet C J hI hIn hcompat := by
  have hbelow : ¬ IsGreatest (I none) (xInf.time : ℝ) := fun hg =>
    let ⟨s, hs, hlt⟩ := htop; absurd (hg.2 hs) (not_le.2 hlt)
  obtain ⟨s₀, hs₀, hs₀t⟩ := hS.leftOpen none _ ((P none).subset xInf.time.2)
  obtain ⟨s₁, hs₁, hs₁t⟩ := htop
  obtain ⟨a, ha1, ha1', ha0⟩ : ∃ a, -Tm < a ∧ s₀ - xInf.time < a ∧ a < 0 :=
    ⟨max (-Tm) (s₀ - xInf.time) / 2, by linarith [le_max_left (-Tm) (s₀ - xInf.time)],
      by linarith [le_max_right (-Tm) (s₀ - xInf.time)], by
        linarith [max_lt (by linarith : -Tm < 0) (by linarith : s₀ - xInf.time < 0)]⟩
  obtain ⟨b, hb0, hb1, hb1'⟩ : ∃ b, 0 < b ∧ b < Tp ∧ b < s₁ - xInf.time :=
    ⟨min Tp (s₁ - xInf.time) / 2, by linarith [lt_min hTp (by linarith : 0 < s₁ - xInf.time)],
      by linarith [min_le_left Tp (s₁ - xInf.time)], by
        linarith [min_le_right Tp (s₁ - xInf.time), lt_min hTp (by linarith : 0 < s₁ - xInf.time)]⟩
  obtain ⟨m, hm0, hm1, hm1'⟩ : ∃ m, 0 < m ∧ m < -a ∧ m < b :=
    ⟨min (-a) b / 2, by linarith [lt_min (by linarith : 0 < -a) hb0],
      by linarith [min_le_left (-a) b, lt_min (by linarith : 0 < -a) hb0],
      by linarith [min_le_right (-a) b, lt_min (by linarith : 0 < -a) hb0]⟩
  obtain ⟨ρ, hρ, hρm, hρC, hρr⟩ :=
    exists_regularClauses_scale H Cc a b hm0 (show D / 4 < D / 2 by linarith)
  have h0 : (0 : ℝ) ∈ Icc (a + m) (b - m) := ⟨by linarith, by linarith⟩
  refine isSmoothAt_of_forall_subseq_eventually hbelow xs hconv hρ fun σ hσ => ?_
  have hPσ := hσ.tendsto_atTop.eventually hP
  have hPσ2 := hσ.tendsto_atTop.eventually (eventually_isOpenUnscathed_rmBoundedOn hP)
  obtain ⟨St, -⟩ := ParabolicStage.exists_isOfLocalFlowLimit (r := D / 2)
    (hS.comp_strictMono hσ) (fun o => hI (o.map σ)) (fun o => hIn (o.map σ))
    (fun o => hcompat (o.map σ)) xInf (fun n => xs (σ n))
    ((pointConvergesWithin_congr (extend_comp σ xInf xs) J).mp (hconv.comp_strictMono hσ))
    hD hc hPσ (by linarith) ha0 hb0 (by linarith) ⟨s₀, hs₀, by linarith⟩ ⟨s₁, hs₁, by linarith⟩
    (by linarith) (by linarith)
  have hev := St.eventually_regularClauses (hS.comp_strictMono hσ) hPσ2 (by linarith)
    (by linarith) hρ hρm hρC hρr
  obtain ⟨αv, hαv, hevv⟩ := St.exists_le_regularBallVolume (hS.comp_strictMono hσ) hPσ2
    (by linarith) (by linarith) hm0 hρ hρr
  have hc0 := St.center_mem_ball (r' := D / 4) (by linarith)
  refine ⟨St.sub, St.strictMono_sub, ?_, ?_⟩
  · filter_upwards [hev, St.strictMono_sub.tendsto_atTop.eventually hPσ] with k hk hk'
    obtain ⟨h, -⟩ := hk'
    obtain ⟨hp, hU, hRm⟩ := hk 0 h0 _ hc0
    rw [St.toSpaceTime_center_add_zero k hp] at hU hRm
    exact ⟨h, hU, hRm⟩
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hαv) (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hevv] with k hk
    obtain ⟨hp, hvol⟩ := hk 0 h0 _ hc0
    rwa [St.toSpaceTime_center_add_zero k hp] at hvol

/-! ## One stage up to its vanishing time, and B6a -/

/-- The facts of one stage at a vanishing time `T_s ≤ b` of its density limit `v′`: `T_s > 0`
(T0 with B6-2's `mem_smoothSet_center`), and, if `T_s < b`, the death of `x_∞` at
`t(x_∞) + T_s` (B6.V and GAP-A). -/
private theorem ParabolicStage.stage_facts {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    (ha0 : a < 0) (hb0 : 0 < b)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × St.domain → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ))
    (hlim : ∀ κ : ℕ → ℕ, StrictMono κ → TendstoLocallyUniformlyOn
      (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
        (nonterminalDensity (hI (some (St.sub (φ (κ k))))) (P (some (St.sub (φ (κ k))))).conjugate)
        (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ))
    {r' Ts : ℝ} (hr' : 0 < r') (hr'r : r' < r)
    (hpos : ∀ σ ∈ Ioo a Ts, ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
      0 < v (σ, y))
    (hzero : ∀ σ ∈ Ioo a b, Ts ≤ σ →
      ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r', v (σ, y) = 0) :
    0 < Ts ∧ (Ts < b → (xInf.time : ℝ) + Ts ∉
      (regularSpacetime hI hIn hcompat none).survivalTimes ⟨xInf, hx⟩) := by
  obtain ⟨s, hs, hbs⟩ := hb
  have hc0 := St.density_limit_pos_center hS hconv hx ha0 hb0 ⟨s, hs, hbs⟩ hφ
    (St.mem_smoothSet_center hS hconv hP ha0 hb0 (by linarith) ⟨s, hs, by linarith⟩ hφ) hlim
  have hTs0 : 0 < Ts := by
    by_contra hle
    have := hzero 0 ⟨ha0, hb0⟩ (not_lt.1 hle) _ (St.center_mem_ball hr')
    linarith
  refine ⟨hTs0, fun hlt => not_mem_survivalTimes_of_supTendstoZero hS
    (St.supTendstoZero_of_vanishingTime hS hconv hx hP ha0 hb0 ha ⟨s, hs, hbs⟩ hφ hv hlim hr'r
      hTs0 hlt hpos hzero (half_lt_self hr')) ⟨s, hs, by linarith⟩
    ((regularSpacetime hI hIn hcompat none).mem_sliceBall_self (half_pos hr'))
    (lt_add_of_pos_right _ hTs0) ((regularSpacetime hI hIn hcompat none).survivesTo_self _)⟩

/-- **The union over stages of top `b`** (PLAN §2.4): if `P°(x_∞; D₀, -T₀, T)`, `T ≤ b`, is
unscathed, every such stage has `T_s ≥ T`, and B6.C's outputs cover `P°(x_∞; D, -T⁻, T)`. -/
private theorem isOpenUnscathed_of_ref {H : ℝ≥0} (hS : Setting P C J H)
    {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {Cc c : ℝ} (hD : 0 < D) (hTm : 0 < Tm) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    {b T D₀ T₀ : ℝ} (hb0 : 0 < b) (hbTp : b < Tp) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    (hTb : T ≤ b) (hD₀ : 0 < D₀) (hT₀ : 0 < T₀)
    (href : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₀ T₀ T) :
    (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D Tm T := by
  have hP2 := eventually_isOpenUnscathed_rmBoundedOn hP
  refine RicciFlowSpacetime.isOpenUnscathed_of_forall (fun t ht => ?_) hD hTm
    fun D₁ hD₁ T₁m hT₁m hroom => ?_
  · obtain ⟨s, hs, hst⟩ := hS.leftOpen none t ((P none).subset ht)
    exact ⟨s, hS.fullyDefined none hs, hst⟩
  obtain ⟨s₂, hs₂, hs₂lt⟩ := hroom
  replace hs₂lt : s₂ < (xInf.time : ℝ) - T₁m := hs₂lt
  obtain ⟨a, ha1, ha2⟩ := exists_between (max_lt (by linarith [hT₁m.2]) (by linarith) :
    max (-Tm) (s₂ - xInf.time) < -T₁m)
  rw [max_lt_iff] at ha1
  have ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a := ⟨s₂, (P none).subset hs₂, by linarith⟩
  obtain ⟨St, hSt⟩ := ParabolicStage.exists_isOfLocalFlowLimit (r := (D₁ + D) / 2) hS hI hIn
    hcompat xInf xs hconv hD hc hP (by linarith) (by linarith [hT₁m.1]) hb0 hbTp ha hb
    (by linarith [hD₁.1]) (by linarith [hD₁.2])
  obtain ⟨φ, hφ, v, hv, hv0, hpde, hlim⟩ := St.exists_density_limit_along_subseq hSt
  have hlim' := fun κ (hκ : StrictMono κ) => (hlim κ hκ).1
  obtain ⟨Ts, ⟨-, hTsb⟩, hpos, hzero⟩ := St.exists_vanishingTime (by linarith [hT₁m.1]) hv hv0
    hpde (r' := (3 * D₁ + D) / 4) (by linarith [hD₁.2])
  obtain ⟨hTs0, hdeath⟩ := St.stage_facts hS hconv hx hP2 (by linarith [hT₁m.1]) hb0 ha hb hφ hv
    hlim' (by linarith [hD₁.1]) (by linarith [hD₁.2]) hpos hzero
  obtain ⟨s, hs, hbs⟩ := hb
  have hle : T ≤ Ts := not_lt.1 fun hlt => hdeath (hlt.trans_le hTb)
    (href.2 _ ((regularSpacetime hI hIn hcompat none).mem_sliceBall_self hD₀)
      ⟨⟨show (xInf.time : ℝ) - T₀ < xInf.time + Ts by linarith,
        show (xInf.time : ℝ) + Ts < xInf.time + T by linarith⟩,
        (hI none).out xInf.time.2 (hS.fullyDefined none hs) ⟨by linarith, by linarith⟩⟩)
  obtain ⟨_, -, hU, -⟩ := St.exists_unscathed_of_pos hS hconv hx hP2 (by linarith [hT₁m.1]) hb0 ha
    ⟨s, hs, hbs⟩ hφ hv hlim' (by linarith [hD₁.2] : (3 * D₁ + D) / 4 < (D₁ + D) / 2) hTs0 hTsb
    hpos hD₁.1 (by linarith [hD₁.2]) hT₁m.1 ha2
  exact hU.mono_right hle

/-- **B6a: the vanishing time of every stage is `min(b, T*)`** (Theorem 9.24, TeX l.6264–6273;
plan F1). This identifies the intrinsic `T* = unscathedTime` (B6-1, the largest height of an
unscathed `P°(x_∞; D, -T⁻, ·)` under the cap) with the paper's `T*` of TeX l.6265, the time given
by the strong maximum principle for `v′`: on any parabolic stage with window `[a, b] ∋ 0` with
room, any density limit `v′` along `φ` and any vanishing time `T_s ≤ b` of `v′` on `B(x′, r′)`,
`T_s = min(b, T*)`. Route: the SMP time gives an unscathed `P°` (B6.C, and the union over stages
of the same top), so `T_s ≤ T*`; and (a), here the death of `x_∞` at `t(x_∞) + T_s` when `T_s < b`
(B6.V and GAP-A), rules out a larger height. In particular, when `T_s < b`, `T_s = T*` depends
only on `R^∞`, not on the stage or the subsequence (B6a; review R-AIR30 A2). -/
theorem ParabolicStage.vanishingTime_eq_min_unscathedTime {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {Cc c : ℝ} (hD : 0 < D) (hTm : 0 < Tm) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (ha0 : a < 0) (hb0 : 0 < b) (hbTp : b < Tp)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × St.domain → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ))
    (hlim : ∀ κ : ℕ → ℕ, StrictMono κ → TendstoLocallyUniformlyOn
      (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
        (nonterminalDensity (hI (some (St.sub (φ (κ k))))) (P (some (St.sub (φ (κ k))))).conjugate)
        (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ))
    {r' Ts : ℝ} (hr' : 0 < r') (hr'r : r' < r) (hTsb : Ts ≤ b)
    (hpos : ∀ σ ∈ Ioo a Ts, ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
      0 < v (σ, y))
    (hzero : ∀ σ ∈ Ioo a b, Ts ≤ σ →
      ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r', v (σ, y) = 0) :
    Ts = min b ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp) := by
  have hP2 := eventually_isOpenUnscathed_rmBoundedOn hP
  obtain ⟨hTs0, hdeath⟩ := St.stage_facts hS hconv hx hP2 ha0 hb0 ha hb hφ hv hlim hr' hr'r hpos
    hzero
  obtain ⟨s₁, hs₁, hbs₁⟩ := hb
  obtain ⟨_, -, href, -⟩ := St.exists_unscathed_of_pos hS hconv hx hP2 ha0 hb0 ha
    ⟨s₁, hs₁, hbs₁⟩ hφ hv hlim hr'r hTs0 hTsb hpos (D₁ := r' / 2) (T₁m := -a / 2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h1 : Ts ≤ (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp :=
    RicciFlowSpacetime.le_unscathedTime ⟨hTs0, by linarith⟩ (fun s hs => by
      have := hs (hS.fullyDefined none hs₁)
      change (xInf.time : ℝ) + Ts ≤ s
      linarith)
      (isOpenUnscathed_of_ref hS hconv hx hD hTm hc hP hb0 hbTp ⟨s₁, hs₁, hbs₁⟩ hTsb
        (half_pos hr') (by linarith) href)
  refine le_antisymm (le_min hTsb h1) (not_lt.1 fun hlt => ?_)
  have hT := lt_of_lt_of_le hlt (min_le_right _ _)
  exact hdeath (lt_of_lt_of_le hlt (min_le_left _ _))
    ((RicciFlowSpacetime.isOpenUnscathed_unscathedTime (hTs0.trans hT)).2 _
      ((regularSpacetime hI hIn hcompat none).mem_sliceBall_self hD)
      ⟨⟨show (xInf.time : ℝ) - Tm < xInf.time + Ts by linarith,
        show (xInf.time : ℝ) + Ts < xInf.time +
          (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp by linarith⟩,
        (hI none).out xInf.time.2 (hS.fullyDefined none hs₁) ⟨by linarith, by linarith⟩⟩)

/-- **A stage read at `min(b, T*)`** (TeX l.6240–6273): `0 < T*`, the density limit `v′` along
`φ`, `v′ = 0` on `[T*, b) × B(x′, r′)`, B6.C at `min(b, T*)`, and, if `T* < b`, the sup clause at
`T*` (`vanishingTime_eq_min_unscathedTime` on B6-1's vanishing time of `v′`). -/
theorem ParabolicStage.exists_density_limit_unscathedTime {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {Cc c : ℝ} (hD : 0 < D) (hTm : 0 < Tm) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (ha0 : a < 0) (hb0 : 0 < b)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {r' : ℝ} (hr' : 0 < r') (hr'r : r' < r) :
    0 < (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × St.domain → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ) ∧
      (∀ κ : ℕ → ℕ, StrictMono κ → CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
        (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
          (nonterminalDensity (hI (some (St.sub (φ (κ k)))))
            (P (some (St.sub (φ (κ k))))).conjugate)
          (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v) ∧
      (∀ σ ∈ Ioo a b, (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp ≤ σ →
        ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r', v (σ, y) = 0) ∧
      (∀ D₁ T₁m : ℝ, 0 < D₁ → D₁ < r' → 0 < T₁m → a < -T₁m → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₁ T₁m
          (min b ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp)) ∧
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩ D₁ T₁m
            (min b ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp)) ⊆
          smoothSet (P := fun o => P (o.map (St.sub ∘ φ ∘ ψ)))
            (C.reindex (Option.map (St.sub ∘ φ ∘ ψ))) J (fun o => hI (o.map (St.sub ∘ φ ∘ ψ)))
            (fun o => hIn (o.map (St.sub ∘ φ ∘ ψ)))
            (fun o => hcompat (o.map (St.sub ∘ φ ∘ ψ)))) ∧
      ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp < b →
        ∀ D' < r', (regularSpacetime hI hIn hcompat none).SupTendstoZero
          ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, hx⟩ D')
          ((xInf.time : ℝ) +
            (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp)
          (fun z => nonterminalDensity (hI none) (P none).conjugate z.1)) := by
  have hbTp : b < Tp := by obtain ⟨-, h, -⟩ := hSt; exact h
  have hP2 := eventually_isOpenUnscathed_rmBoundedOn hP
  obtain ⟨φ, hφ, v, hv, hv0, hpde, hlim⟩ := St.exists_density_limit_along_subseq hSt
  have hlim' := fun κ (hκ : StrictMono κ) => (hlim κ hκ).1
  obtain ⟨Ts, ⟨-, hTsb⟩, hpos, hzero⟩ := St.exists_vanishingTime (ha0.trans hb0) hv hv0 hpde hr'r
  have hTs0 := (St.stage_facts hS hconv hx hP2 ha0 hb0 ha hb hφ hv hlim' hr' hr'r hpos hzero).1
  obtain rfl := St.vanishingTime_eq_min_unscathedTime hS hconv hx hD hTm hc hP ha0 hb0 hbTp ha hb
    hφ hv hlim' hr' hr'r hTsb hpos hzero
  refine ⟨hTs0.trans_le (min_le_right _ _), φ, hφ, v, hv, hlim,
    fun σ hσ hTσ => hzero σ hσ ((min_le_right _ _).trans hTσ),
    fun D₁ T₁m hD₁ hD₁r hT₁m haT => St.exists_unscathed_of_pos hS hconv hx hP2 ha0 hb0 ha hb hφ
      hv hlim' hr'r hTs0 hTsb hpos hD₁ hD₁r hT₁m haT, fun hTb D' hD' => ?_⟩
  rw [min_eq_right hTb.le] at hTs0 hpos hzero
  exact St.supTendstoZero_of_vanishingTime hS hconv hx hP2 ha0 hb0 ha hb hφ hv hlim' hr'r hTs0 hTb
    hpos hzero hD'

end Bamler.MetricFlow.SmoothConvergence
