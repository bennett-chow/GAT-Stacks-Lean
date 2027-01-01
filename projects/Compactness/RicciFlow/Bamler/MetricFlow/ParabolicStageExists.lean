/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicStage
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedAssembly
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitZeroDim

/-!
# Existence of the parabolic stage of Theorem 9.24

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24, TeX
l.6240–6241: after passing to a subsequence, the flow boxes over `B(x_i, D)` converge to Hamilton's
limit `P′` with maps `ψ′_i`. Steps B1.1–B1.2 of scout S-924B's plan (lane B1R).

## Main results

- `ParabolicStage.dim_le_floor`: the dimension of a slice manifold of an `H`-concentrated, almost
  always intrinsic flow is at most `⌊H/4⌋` (journal Proposition 9.18).
- `ParabolicStage.exists_window`: the enlarged window `[a₂, b₂]` of step B1.1.
- `ParabolicStage.exists_of_forall_ofLocalFlowLimit`: a property of all stages built from a local
  flow limit by `ParabolicStage.ofLocalFlowLimit` holds for some stage.
- `exists_parabolicStage`: a parabolic stage exists (S-924B's probe statement, verbatim).

## Proof

The window `[a, b]` is enlarged to `[a₂, b₂]` inside `(-T⁻′, T⁺′)` with `t_∞ + (-T⁻′, T⁺′)` inside
`I^∞`, so that eventually `t_n + (-T⁻′, T⁺′) ⊆ I^n`. A pigeonhole on the dimension `m ≤ ⌊H/4⌋`
gives a subsequence along which the open flow boxes over `B(x_n, D)` of dimension `m` are defined,
and IC-95's `exists_twoSided_localFlowLimit` (for `m > 0`) or the static point (for `m = 0`)
gives a local flow limit of their time-shifted metrics; `ParabolicStage.ofLocalFlowLimit` (B1.3)
assembles the stage.

## Labels

All four results are **P** from their hypotheses. No C, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter

attribute [local instance] borelOf

/-- **The dimension of a slice manifold is at most `⌊H/4⌋`** (Theorem 9.24, TeX l.6240, through
journal Proposition 9.18; step B1.2 of S-924B): a point of the `n`-dimensional slice manifold has
local dimension `n` (`SliceManifold.exists_mem_range`), and
`HasLocalDimension.four_mul_le_of_isHConcentrated` gives `4 n ≤ H`. -/
theorem ParabolicStage.dim_le_floor {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) {t : ℝ} {n : ℕ} (z : SliceManifold F t n) :
    n ≤ ⌊(H : ℝ) / 4⌋₊ := by
  obtain ⟨φ, hφ, p, hp⟩ := z.exists_mem_range
  have ht : (((z : F.regularPart) : F.SpaceTime).time : ℝ) = p.2 := by
    rw [← hp]
    rfl
  have hx : F.HasLocalDimension ((z : F.regularPart) : F.SpaceTime) n :=
    ⟨φ, hφ, ht ▸ p.2.2.2, ⟨(p.1, inclusion φ.openTimes_subset p.2), congrArg Subtype.val hp⟩⟩
  have h4 := hx.four_mul_le_of_isHConcentrated hI hIl hH hai
  exact Nat.le_floor (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]; linarith)

/-- **B1.1: the enlarged window** (Theorem 9.24, TeX l.6240; step B1.1 of S-924B): for
`-T⁻ < a < 0 < b < T⁺` and times `s₁ < t + a`, `t + b < s₂`, there are `T⁻′ ≤ T⁻`, `T⁺′ ≤ T⁺` and
`-T⁻′ < a₂ < min a 0`, `max b 0 < b₂ < T⁺′` with `s₁ < t - T⁻′` and `t + T⁺′ < s₂`. -/
theorem ParabolicStage.exists_window {Tm Tp a b t s₁ s₂ : ℝ} (hTm : -Tm < a) (ha0 : a < 0)
    (hb0 : 0 < b) (hTp : b < Tp) (hs₁ : s₁ < t + a) (hs₂ : t + b < s₂) :
    ∃ Tm' Tp' a₂ b₂ : ℝ, Tm' ≤ Tm ∧ Tp' ≤ Tp ∧ -Tm' < a₂ ∧ a₂ < a ∧ a₂ < 0 ∧ b < b₂ ∧ 0 < b₂ ∧
      b₂ < Tp' ∧ s₁ < t - Tm' ∧ t + Tp' < s₂ := by
  obtain ⟨α, hα1, hα2, hαa⟩ : ∃ α : ℝ, -Tm ≤ α ∧ s₁ - t ≤ α ∧ α < a :=
    ⟨max (-Tm) (s₁ - t), le_max_left _ _, le_max_right _ _, max_lt hTm (by linarith)⟩
  obtain ⟨β, hβ1, hβ2, hbβ⟩ : ∃ β : ℝ, β ≤ Tp ∧ β ≤ s₂ - t ∧ b < β :=
    ⟨min Tp (s₂ - t), min_le_left _ _, min_le_right _ _, lt_min hTp (by linarith)⟩
  exact ⟨-(3 * α + a) / 4, (b + 3 * β) / 4, (α + a) / 2, (b + β) / 2, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **B1.1–B1.2: every property of all stages built by B1.3 holds for some stage** (Theorem 9.24,
TeX l.6240–6241; steps B1.1–B1.2 of S-924B). Under the hypotheses of `exists_parabolicStage`,
there are a window `-T⁻′ < a₂ < a`, `b < b₂ < T⁺′` with `0 < T⁻′`, `0 < T⁺′`, a dimension `m`, a
strictly increasing `σ`, and a local flow limit of the time-shifted metrics of the open flow boxes
over `B(x_{σ i}, D)` (IC-95's `exists_twoSided_localFlowLimit` for `m > 0`, the static point for
`m = 0`) with the data of `ParabolicStage.ofLocalFlowLimit`. So a property `Φ` of every stage
`ofLocalFlowLimit …` holds for some stage. Used for the stage (`exists_parabolicStage`) and for its
density limit (B1.4, `exists_parabolicStage_density_limit`). -/
theorem ParabolicStage.exists_of_forall_ofLocalFlowLimit {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp Cc c a b r : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hTm : -Tm < a) (ha0 : a < 0) (hb0 : 0 < b) (hTp : b < Tp)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    (hr : 0 < r) (hrD : r < D)
    {Φ : ParabolicStage hI hIn hcompat xs D Tm Tp a b r → Prop}
    (hΦ : ∀ (Tm' Tp' a₂ b₂ R : ℝ) (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
      (hreg : ∀ i, xs (σ i) ∈ (P (some (σ i))).flow.regularPart)
      (hU : ∀ i, (regularSpacetime hI hIn hcompat (some (σ i))).IsOpenUnscathed
        ⟨xs (σ i), hreg i⟩ D Tm' Tp') (hm : 0 < Tm') (hp : 0 < Tp')
      (hwin : ∀ i, Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') ⊆
        (P (some (σ i))).times)
      (hTm' : -Tm' < a₂) (hTp' : b₂ < Tp') (ha₂ : a₂ < a) (hb₂ : b < b₂)
      (hab₂ : 2 * a₂ - b₂ < b₂)
      (g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 m) (SliceManifold.sliceBallOpens (hI (some (σ i)))
        (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D))
      (hg : ∀ i s, g i s = SliceManifold.flowBoxMetric (hI (some (σ i))) (hIn (some (σ i)))
        (hcompat (some (σ i))) _ (((xs (σ i)).time : ℝ) + s))
      (y : ∀ i, SliceManifold.sliceBallOpens (hI (some (σ i))) (hIn (some (σ i)))
        (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D)
      (hy : ∀ i, ((y i).1 : (P (some (σ i))).flow.regularPart) = ⟨xs (σ i), hreg i⟩)
      (L : LocalFlowLimit g y hab₂ 0 R)
      (hcap : ∀ k, riemannianClosedBallOf (g (L.sub k) 0) (y (L.sub k)) r ⊆
        Subtype.val '' (L.chart k '' (L.domain : Set L.Q)))
      (hball : ∀ r' < r,
        IsCompact (closure (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')) ∧
          IsPreconnected (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')),
      Φ (ParabolicStage.ofLocalFlowLimit hσ hreg hU hm hp hwin hTm hTp hTm' hTp' hrD.le ha₂ hb₂
        hab₂ hg hy L hcap hball)) :
    ∃ St, Φ St := by
  obtain ⟨s₁, hs₁, hs₁a⟩ := ha
  obtain ⟨s₂, hs₂, hs₂b⟩ := hb
  -- B1.1: the enlarged window `[a₂, b₂] ⊆ (-T⁻′, T⁺′)`
  obtain ⟨Tm', Tp', a₂, b₂, hTmT, hTpT, hTm', ha₂, ha₂0, hb₂, hb₂0, hTp', hs₁T, hs₂T⟩ :=
    ParabolicStage.exists_window hTm ha0 hb0 hTp hs₁a hs₂b
  have hm : 0 < Tm' := by linarith only [hTm', ha₂0]
  have hp : 0 < Tp' := by linarith only [hb₂0, hTp']
  have hab₂ : 2 * a₂ - b₂ < b₂ := by linarith only [ha₂0, hb₂0]
  -- B1.2: the sequence layer
  have htc : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff C _ _ J).1 hconv).1
  have hev1 : ∀ᶠ n in atTop, s₁ < ((xs n).time : ℝ) - Tm' ∧ ((xs n).time : ℝ) + Tp' < s₂ :=
    (htc.eventually (Ioo_mem_nhds (show s₁ + Tm' < (xInf.time : ℝ) by linarith only [hs₁T])
      (show (xInf.time : ℝ) < s₂ - Tp' by linarith only [hs₂T]))).mono fun n hn =>
        ⟨by linarith only [hn.1], by linarith only [hn.2]⟩
  have hev2 : ∀ᶠ n in atTop, Icc s₁ s₂ ⊆ I (some n) :=
    (hS.converges s₁ s₂ ((hS.ordConnected none).out hs₁ hs₂)).2.1.mono fun _ hn => hn.1
  have hev : ∀ᶠ n in atTop, ∃ m ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1),
      ∃ h : xs n ∈ (P (some n)).flow.regularPart,
        (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
        (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
          ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
        ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D ∧
        Ioo (((xs n).time : ℝ) - Tm') ((xs n).time + Tp') ⊆ (P (some n)).times ∧
        ∃ x₀ : SliceManifold (P (some n)).flow ((xs n).time : ℝ) m,
          (x₀ : (P (some n)).flow.regularPart) = ⟨xs n, h⟩ := by
    filter_upwards [hP, hev1, hev2] with n hn hn1 hn2
    obtain ⟨h, hU, hRm, hvol⟩ := hn
    obtain ⟨m, x₀, hx₀⟩ :=
      SliceManifold.exists_val_eq (⟨xs n, h⟩ : (P (some n)).flow.regularPart)
    have hIl : ∀ s ∈ (P (some n)).times, ∃ s' ∈ (P (some n)).times, s' < s := by
      rw [hS.times_eq]
      exact hS.leftOpen (some n)
    refine ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le (ParabolicStage.dim_le_floor (hI (some n))
      hIl (hS.hConcentrated (some n)) (hS.almostAlwaysIntrinsic n) x₀)), h, hU, hRm, hvol,
      fun s hs => ?_, x₀, hx₀⟩
    rw [hS.times_eq]
    exact hn2 ⟨by linarith only [hs.1, hn1.1], by linarith only [hs.2, hn1.2]⟩
  obtain ⟨m, -, hfreq⟩ := exists_mem_frequently_of_eventually_exists_mem _ hev
  obtain ⟨σ, hσ, hgood⟩ := extraction_of_frequently_atTop hfreq
  choose hreg hU hRm hvol hwin x₀ hx₀ using hgood
  have hU' : ∀ i, (regularSpacetime hI hIn hcompat (some (σ i))).IsOpenUnscathed
      ⟨xs (σ i), hreg i⟩ D Tm' Tp' := fun i =>
    ⟨(hU i).1, fun z hz => (inter_subset_inter_left _
      (Ioo_subset_Ioo (by linarith only [hTmT]) (by linarith only [hTpT]))).trans
        ((hU i).2 z hz)⟩
  -- the time-shifted flow-box metrics and the centres
  obtain ⟨g, hg⟩ : ∃ g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 m)
      (SliceManifold.sliceBallOpens (hI (some (σ i))) (hIn (some (σ i))) (hcompat (some (σ i))) m
        ⟨xs (σ i), hreg i⟩ D),
      ∀ i s, g i s = SliceManifold.flowBoxMetric (hI (some (σ i))) (hIn (some (σ i)))
        (hcompat (some (σ i))) _ (((xs (σ i)).time : ℝ) + s) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ∀ i, SliceManifold.sliceBallOpens (hI (some (σ i))) (hIn (some (σ i)))
      (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D,
      ∀ i, ((y i).1 : (P (some (σ i))).flow.regularPart) = ⟨xs (σ i), hreg i⟩ :=
    ⟨fun i => ⟨x₀ i, SliceManifold.mem_sliceBallOpens_self (hI _) (hIn _) (hcompat _) (hx₀ i) hD⟩,
      hx₀⟩
  -- the local flow limit (IC-95, or the static point in dimension `0`)
  obtain ⟨R, L, hcap, hball⟩ : ∃ R : ℝ, ∃ L : LocalFlowLimit g y hab₂ 0 R,
      (∀ k, riemannianClosedBallOf (g (L.sub k) 0) (y (L.sub k)) r ⊆
        Subtype.val '' (L.chart k '' (L.domain : Set L.Q))) ∧
      ∀ r' < r,
        IsCompact (closure (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')) ∧
          IsPreconnected (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r') := by
    by_cases hm0 : m = 0
    · subst hm0
      have := subsingleton_euclideanSpace_of_eq_zero (n := 0) rfl
      refine ⟨0, LocalFlowLimit.staticPoint g y hab₂ 0 0, fun k z hz => ?_, fun r' _ => ?_⟩
      · have hz' := mem_connectedComponentOpen_of_mem_closedBall (g k 0) (y k) hz
        have hsub := subsingleton_connectedComponentOpen_of_subsingleton (I := 𝓡 0) (y k)
        exact ⟨⟨z, hz'⟩, ⟨(0 : EuclideanSpace ℝ (Fin 0)), mem_univ _,
          @Subsingleton.elim _ hsub _ _⟩, rfl⟩
      · have hs : ∀ S : Set (LocalFlowLimit.staticPoint g y hab₂ 0 0).domain, S.Subsingleton :=
          fun S p _ q _ => Subtype.ext (@Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) _ _ _)
        exact ⟨(hs _).isCompact, (hs _).isPreconnected⟩
    · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; exact hm0⟩
      have : ∀ i, SigmaCompactSpace (SliceManifold.sliceBallOpens (hI (some (σ i)))
          (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D) := fun i =>
        SliceManifold.sigmaCompactSpace_opens (hI _) (hIn _) _
      refine exists_twoSided_localFlowLimit g y (Tm := Tm') (Tp := Tp') (D := D) (C := Cc)
        (c := c) (r := r) (a := a₂) (b := b₂) hTm' ha₂0 hb₂0 hTp' (fun i => ?_) (fun i z => ?_)
        (fun i D' hD' => ?_) (fun i s hs z => ?_) hc (fun i => ?_) hr hrD
      · have h1 := ((RegularChart.openFlowBox (hI (some (σ i))) (hIn (some (σ i)))
          (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ (hU' i) hm hp).isRicciFlowOn.comp_const_add
            ((xs (σ i)).time : ℝ)).mono (J' := Ioo (-Tm') Tp') fun s hs => by
          have h2 : ((xs (σ i)).time : ℝ) + s ∈
              Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') :=
            ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
          exact RegularChart.mem_times_openFlowBox _ _ _ m _ (hU' i) hm hp h2 (hwin i h2)
        rewrite [show g i = fun s => _ from funext (hg i)]
        exact h1
      · rewrite [hg, add_zero]
        exact RegularChart.riemannianEDistOf_openFlowBox_lt _ _ _ m _ (hU' i) hm hp (y i) (hy i) z
      · rewrite [hg, add_zero]
        exact RegularChart.isCompact_closure_riemannianBallOf_openFlowBox _ _ _ m _ (hU' i) hm hp
          (y i) (hy i) hD'
      · rewrite [hg]
        have h1 : ((xs (σ i)).time : ℝ) + s ∈
            Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') :=
          ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
        have h2 : ((xs (σ i)).time : ℝ) + s ∈
            Ioo (((xs (σ i)).time : ℝ) - Tm) ((xs (σ i)).time + Tp) :=
          ⟨by linarith only [hs.1, hTmT], by linarith only [hs.2, hTpT]⟩
        have hs' := RegularChart.mem_openTimes_openFlowBox _ _ _ m _ (hU' i) hm hp
          (RegularChart.mem_times_openFlowBox _ _ _ m _ (hU' i) hm hp h1 (hwin i h1))
        exact hRm i (RegularChart.openFlowBox (hI (some (σ i))) (hIn (some (σ i)))
          (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ (hU' i) hm hp).toRegularPartChart ⟨_, rfl⟩
          (z, ⟨_, hs'⟩) (RegularChart.toRegularPartChart_openFlowBox_mem _ _ _ m _ (hU' i) hm hp
            (y i) (hy i) z hs' h2)
      · rewrite [hg, add_zero]
        have h1 := hvol i
        rewrite [regularBallVolume, dite_eq_left (hreg i)] at h1
        exact h1.trans (RegularChart.sliceVolume_sliceBall_le_openFlowBox _ _ _ m _ (hU' i) hm hp
          (y i) (hy i))
  exact ⟨_, hΦ Tm' Tp' a₂ b₂ R m σ hσ hreg hU' hm hp hwin hTm' hTp' ha₂ hb₂ hab₂ g hg y hy L
    hcap hball⟩

/-- **B1.1–B1.3: a parabolic stage exists** (Theorem 9.24, TeX l.6240–6241; S-924B's probe
statement `exists_parabolicStage`, verbatim). In the setting of Section 9.4, let `x_n → x_∞`
within the correspondence, and suppose that eventually `x_n` is regular with `P°(x_n; D, -T⁻, T⁺)`
unscathed, `|Rm| ≤ C` on it and `|B(x_n, D)| ≥ c`. For every window `-T⁻ < a < 0 < b < T⁺` with
room in `I^∞` on both sides of `t_∞ + [a, b]` and every `0 < r < D`, a parabolic stage exists:
`ParabolicStage.exists_of_forall_ofLocalFlowLimit` with the trivial property. -/
theorem exists_parabolicStage {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp Cc c a b r : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hTm : -Tm < a) (ha0 : a < 0) (hb0 : 0 < b) (hTp : b < Tp)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    (hr : 0 < r) (hrD : r < D) :
    Nonempty (ParabolicStage hI hIn hcompat xs D Tm Tp a b r) := by
  obtain ⟨St, -⟩ := ParabolicStage.exists_of_forall_ofLocalFlowLimit (Φ := fun _ => True) hS hI
    hIn hcompat xInf xs hconv hD hc hP hTm ha0 hb0 hTp ha hb hr hrD
    (by intros; trivial)
  exact ⟨St⟩

end Bamler.MetricFlow.SmoothConvergence
