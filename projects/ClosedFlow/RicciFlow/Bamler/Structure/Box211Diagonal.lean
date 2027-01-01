/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211Tangent
import RicciFlow.Bamler.Structure.Box27DiagonalAssembly

/-! # The diagonal child of box #4: the limit-Nash child and two tools

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_Nash_on_tangent_cones`
(l.7371); Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`, Subsection "Tangent flows
of the limit" (l.4120–4163).

* `Box211DiagonalLimitNashStatement` (**Theorem 2.14 (N2) for a known limit `Q`**): smooth rows
  that are noncollapsed and, on every compact window of `(-∞, 0)`, eventually `𝔽`-close to a
  pair `Q` over `(-∞, 0]` with a singleton slice at `0` have `𝒩_{(μ_{k,t})}(τ) → 𝒩_{x'_∞}(τ)`.
* `box211_tangent_close`: the rescaled pairs of the past of `x` are, on a fixed window, eventually
  `𝔽`-close to the tangent flow `Q`.
* `box211_rowNash_tendsto`: Theorem 2.10 for `𝒳` at a fixed scale, for the smooth entropies of
  the row points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: Theorem 2.14 (N2) for a known limit `Q`** (Bamler III, `RF-30-arxiv-2.tex`,
`Thm_more_general_F_limit`, l.666–671, last sentence, (N2) with `T_∞ = ∞`; Bamler II,
`synthflow31-arxiv-2.tex`, `Thm_conv_to_conv_within_cpt_ti`). Let `S` be smooth rows (Bamler III,
l.643) with `T_k → ∞`, noncollapsed (2.13) at `τ'_0`, and let `Q` be a fully defined, future
continuous, `H_n`-concentrated pair over `(-∞, 0]` whose slice at `0` is one point `x'_∞`. If on
every compact window `[a, b] ⊂ (-∞, 0)` the row pairs are eventually `𝔽`-close to `Q`, then
`𝒩_{(μ_{k,t})}(τ) → 𝒩_{x'_∞}(τ)` for every `τ > 0`.

*Why true.* By `Thm_conv_to_conv_within_cpt_ti` the window convergence is convergence within a
correspondence on compact time-intervals (along a subsequence; since every subsequence of `S`
satisfies the same hypotheses, the conclusion for the whole sequence follows). This is the setting
of Subsection 2.3 with `T_∞ = ∞` and limit `Q_{<0}`, whose conjugate heat flow is `ν_{x'_∞;·}`:
`Q` is defined at `0`, so its conjugate heat flow at `0` is the Dirac mass at `x'_∞`. Theorem 2.14
(N2), with `x_max = x'_∞`, gives `𝒩_{(μ_{k,t})}(τ) → 𝒩_{x'_∞}(τ)`, and `basedNash` is the pointed
Nash entropy of `Q` at `x'_∞` (its density `K(x'_∞; ·)` on `ℛ_{-τ}` is that of `ν_{x'_∞;-τ}`). -/
def Box211DiagonalLimitNashStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (Y τ₀' : ℝ), Tendsto S.T atTop (𝓝 ⊤) → 0 < τ₀' →
    (∀ k, ENNReal.ofReal τ₀' < S.T k) → (∀ k, -Y ≤ S.rowNash k τ₀') →
    ∀ (Q : MetricFlowPair.{0} (Iic (0 : ℝ))) (hQ : Q.HasSingletonSlice 0),
    Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
    Q.flow.IsHConcentrated (bamlerHn n) →
    (∀ a b : ℝ, a < b → ∀ hb : b < 0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop,
      ∀ h' : Icc a b ⊆ limitTimes (S.T k),
        fDistance ((S.pair k).restrict h') (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ <
          ε) →
    ∀ τ : ℝ, 0 < τ → Tendsto (fun k => S.rowNash k τ) atTop (𝓝 (Q.basedNash n hQ τ))

/-- **The rescaled pasts approach the tangent flow on a fixed window.** If `Q` is a tangent flow
of `F` at `x` along `λ_k`, then on a window `[a, b] ⊂ (-∞, 0)`, eventually the `λ_k`-rescaled
pair of the past of `x` is `ε`-close to `Q`. -/
theorem box211_tangent_close {I : Set ℝ} {F : MetricFlow.{0} I} {t : I} {x : F.Slice t}
    {Q : MetricFlowPair.{0} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : F.IsTangentFlowAlong t x Q scale) (hI : I.OrdConnected) {a b : ℝ} (hb : b < 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ h : Icc a b ⊆
        parabolicTimes (I ∩ Iic (t : ℝ)) (scale k) (-((scale k : ℝ) ^ 2 * t)),
      fDistance ((F.rescaledPointedPair t x (scale k)).restrict h)
        (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ < ε := by
  have hQp := (isTangentFlowAlong_iff_isPastTangentAlong F t x Q scale).1 hQ
  have hK : (I ∩ Iic (t : ℝ)).OrdConnected := hI.inter ordConnected_Iic
  have ht : (t : ℝ) ∈ I ∩ Iic (t : ℝ) := ⟨t.2, mem_Iic.mpr le_rfl⟩
  set T : ℝ := max 1 (-a)
  have hT : 0 < T := lt_max_of_lt_left one_pos
  have hab' : Icc a b ⊆ Icc (-T) 0 := fun s hs =>
    ⟨(neg_le.mpr (le_max_right _ _)).trans hs.1, hs.2.trans hb.le⟩
  filter_upwards [hQp.eventually_Icc_subset hK ht T hT,
    (hQ.2.1 T hT).eventually (gt_mem_nhds hε)] with k hW hdist h
  have hWI : Icc ((t : ℝ) - T / (scale k : ℝ) ^ 2) t ⊆ I := hW.trans inter_subset_left
  have habW : Icc a b ⊆ tangentWindow I t (scale k) T :=
    (tangentWindow_eq_Icc (c := scale k) hWI).symm ▸ hab'
  have h2 := (fDistance_restrict_le_of_subset (F.rescaledPointedPair t x (scale k)) Q
    (tangentWindow_subset_domain I t (scale k) T) (tangentWindow_subset_Iic I t (scale k) T)
    habW measurableSet_Icc ∅).trans_lt hdist
  rw [empty_inter] at h2
  exact h2

/-- **Theorem 2.10 for `𝒳` at a fixed scale, for the smooth row entropies** (Bamler III,
l.616–620): for row points `x_j → x` within `𝔉` and `σ > 0` with `t - σ` a limit time, eventually
`t_j - σ` is a row time, and `𝒩_{x_j, t_j}(σ) → 𝒩_x(σ)`. -/
theorem box211_rowNash_tendsto (hlim : Box210IntrinsicConvergenceStatement)
    (hnull : Box210NullEveryStatement) {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hconv : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    {σ : ℝ} (hσ : 0 < σ) (hb : ((X none).time : ℝ) - σ ∈ L.limit.times) :
    (∀ᶠ j in atTop, ((X (some j)).time : ℝ) - σ ∈ limitTimes (L.toSmoothSeq.T j)) ∧
      Tendsto (fun j => pointedNashEntropy (L.g j) (L.K j) (((X (some j)).time : ℝ) - σ)
        (X (some j)).time (X (some j)).point.val) atTop
        (𝓝 (L.nash (X none).time (X none).point σ)) := by
  have hS := box210Setting L
  have hIn := L.pairFamily_nontrivial
  have hTt : Tendsto (fun j => ((X (some j)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hlimk := hlim L hS hIn (fun o => (X o).time) (fun o => (X o).point) hconv _ hσ hb
    (hnull L hS hIn (X none).time (X none).point _ hb (sub_lt_self _ hσ))
  have hev := eventually_sub_sq_mem_times hS X hb hTt hσ.le
  refine ⟨hev.mono fun j hj => (L.pairs (some j)).subset hj.1, hlimk.congr' ?_⟩
  filter_upwards [hev] with j hj
  exact box210RowNash L j (X (some j)) _ hσ hj.1 hj.2

end RicciFlow.Bamler.Structure
