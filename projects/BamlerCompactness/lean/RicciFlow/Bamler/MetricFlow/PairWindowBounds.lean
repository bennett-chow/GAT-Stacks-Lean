/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessVariance
import RicciFlow.Bamler.MetricFlow.MassDistributionSequence
/-! # Controlled bounds of an original pair on a time window

Input for journal Theorem 7.7 over varying intervals (Inventiones 2023, p. 1225, standing
assumptions p. 1224; arXiv label `Thm_compactness_CF_conv_timewise`). The original pairs
`(X^i, μ^i)` are fully defined over intervals `I^i` and represent classes in
`F^J_{I^i}(H, V, b, r)` (journal Definition 7.1). On a window `W ⊆ I^i` the restricted pair
again lies in an explicit controlled class over `W`, which is what the fixed-interval core
`Bamler.MetricFlowPair.exists_timewise_limit_of_full_bounds` consumes:

* `CompactnessBounds.restrict_of_sSup_eq`: a window with the SAME top as the ambient interval
  keeps the constants `H, V, b`: the terminal bound when the top is a retained window time,
  otherwise the left-limit variance bound, derived from the exact past bound;
* `exists_uniform_past_window_bounds`: a window whose top `sSup W ∈ W` lies at normalized depth
  at most `L` and gap at least `gap` below the ambient top gets the terminal class
  `M_r(V + H L, b')`, with `b'` chosen BEFORE every interval, scale, pair and window. Only the
  depth `L` and the gap enter, never the ambient interval;
* `eventually_subset_of_isCompact`, `eventually_lt_sSup`: for intervals eventually containing
  every limit time (one half of convergence by pointwise eventual membership), compact windows
  of the limit interval lie eventually in the original intervals, and the original tops
  eventually exceed every number below the limit top;
* `eventually_window_compactnessBounds` and `eventually_top_window_compactnessBounds`: hence
  for a compact window of the limit interval, either strictly below its top or reaching a
  retained top, the restricted original pairs eventually satisfy ONE controlled class.

The general retained set `J` of the original class is arbitrary; the depth-dependent variance
`V + H L` is unavoidable on past windows (journal Lemma 3.23 propagation), and the printed
depth-free form is not claimed.
-/
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow
universe u
variable {I J W : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}

/-- Restriction retains the actual distinguished variance at every retained time. -/
theorem restrict_variance (P : MetricFlowPair.{u} I) (hWI : W ⊆ I)
    (t : (P.restrict hWI).times) :
    (P.restrict hWI).conjugate.variance t = P.conjugate.variance ⟨t, t.2.2⟩ := rfl

/-- **Windows keeping the ambient top.** Restrict an original pair in `F^J_I(H, V, b, r)` to a
window `W` of actual times with `sSup W = sSup I`. If the top is a window time it must be
retained by the original class; then the window pair has the same terminal bound. Otherwise
the window pair has the left-limit variance bound `V r²`, derived from the exact past bound of
the original pair. The constants `H, V, b, r` are unchanged. -/
theorem CompactnessBounds.restrict_of_sSup_eq {P : MetricFlowPair.{u} I}
    (h : P.CompactnessBounds J H V b r) (hI : OrdConnected I) (hbounded : BddAbove I)
    (hWI : W ⊆ I) (hWt : W ⊆ P.times) (hsup : sSup W = sSup I)
    (htop : sSup I ∈ W → sSup I ∈ J) :
    (P.restrict hWI).CompactnessBounds W H V b r where
  fully := fun _ ht => ⟨ht, hWt ht⟩
  concentrated := MetricFlow.IsHConcentrated.restrict P.flow h.concentrated inter_subset_right
  terminal hT := by
    have hT' : sSup I ∈ J := htop (hsup ▸ hT)
    have heq : (⟨sSup W, hWt hT⟩ : P.times) = ⟨sSup I, h.fully hT'⟩ := Subtype.ext hsup
    change Compactness.HasVarianceMassBounds (P.conjugate.probability ⟨sSup W, hWt hT⟩) r V b
    rw [heq]
    exact h.terminal hT'
  left_limit _ := by
    apply ConjugateHeatFlow.leftVarianceLimsup_le_of_variance_bound (H := H)
    intro t ht
    rw [restrict_variance, hsup]
    exact h.variance_le_of_lt hI hbounded ⟨t, t.2.2⟩ (hsup ▸ ht)

/-- **Uniform bounds on a past window.** For a depth `L` and a positive gap there is ONE
lower-bound function `b'`, chosen before every interval, scale, pair and window, with the
following property. Let `P` be fully defined over the interval `I` and lie in
`F^J_I(H, V, b, r)` for an arbitrary retained set `J`. Let `W ⊆ I` have its top as a window
time, at normalized depth at most `L` and gap at least `gap` below `sSup I`. Then the window
pair lies in `F^W_W(H, V + H L, b', r)`: its terminal slice has variance at most
`(V + H L) r²` and mass-distribution function at least `b'`. -/
theorem exists_uniform_past_window_bounds (H V L : NNReal) {gap : ℝ} (hgap : 0 < gap) :
    ∃ b' : ℝ → ℝ, (∀ a ∈ Ioc (0 : ℝ) 1, 0 < b' a ∧ b' a ≤ 1) ∧
      ∀ {I J W : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I) {r : ℝ} (_hr : 0 < r)
        {b : ℝ → ℝ} (P : MetricFlowPair.{u} I) (_hP : P.CompactnessBounds J H V b r)
        (_hIt : P.IsFullyDefinedOn I) (hWI : W ⊆ I) (_hWtop : sSup W ∈ W)
        (_hdepth : sSup I - (L : ℝ) * r ^ 2 ≤ sSup W)
        (_hgapW : sSup W ≤ sSup I - gap * r ^ 2),
        (P.restrict hWI).CompactnessBounds W H (V + H * L) b' r := by
  classical
  let τ (n : ℕ) : ℝ := (gap / 2) * (1 / 2 : ℝ) ^ n
  have hτ (n : ℕ) : 0 < τ n := mul_pos (half_pos hgap) (pow_pos (by norm_num) n)
  have hτle (n : ℕ) : τ n ≤ gap / 2 :=
    mul_le_of_le_one_right (half_pos hgap).le (pow_le_one₀ (by norm_num) (by norm_num))
  have hlim : Tendsto τ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (gap / 2)
  obtain ⟨β, hβ⟩ := MetricFlow.exists_massDistribution_lower_bound_of_future_sequence
    H (V + H * L) τ hτ hlim
  let b' : ℝ → ℝ := fun δ => if hδ : δ ∈ Ioo (0 : ℝ) 1 then (β ⟨δ, hδ⟩ : ℝ) else 1 / 2
  have hb' : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b' a ∧ b' a ≤ 1 := by
    intro a _
    by_cases ha : a ∈ Ioo (0 : ℝ) 1
    · simp only [b', ha, ↓reduceDIte]
      exact ⟨(β ⟨a, ha⟩).2.1, (β ⟨a, ha⟩).2.2.le⟩
    · simp only [b', ha, ↓reduceDIte]
      norm_num
  refine ⟨b', hb', ?_⟩
  intro I J W hI hbounded r hr b P hP hIt hWI hWtop hdepth hgapW
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hvar (s : I) (hls : sSup I - (L : ℝ) * r ^ 2 ≤ s) (hsT : (s : ℝ) < sSup I) :
      P.conjugate.variance ⟨s, hIt s.2⟩ ≤ ENNReal.ofReal (((V + H * L : NNReal) : ℝ) * r ^ 2) := by
    apply (hP.variance_le_of_lt hI hbounded ⟨s, hIt s.2⟩ hsT).trans
    apply ENNReal.ofReal_le_ofReal
    simp only [NNReal.coe_add, NNReal.coe_mul]
    nlinarith [H.property]
  refine
    { fully := fun _ ht => ⟨ht, hIt (hWI ht)⟩
      concentrated :=
        MetricFlow.IsHConcentrated.restrict P.flow hP.concentrated inter_subset_right
      terminal := fun hT => ?_
      left_limit := fun hT => absurd hWtop hT }
  let d : I := ⟨sSup W, hWI hT⟩
  have hdT : (d : ℝ) < sSup I := by
    change sSup W < sSup I
    nlinarith
  change Compactness.HasVarianceMassBounds (P.conjugate.probability ⟨sSup W, hIt (hWI hT)⟩)
    r (V + H * L) b'
  rw [Compactness.hasVarianceMassBounds_iff_massDistribution _ r _ b' fun a ha => (hb' a ha).2]
  refine ⟨hvar d hdepth hdT, fun ε hε => ?_⟩
  by_cases hε1 : ε ∈ Ioo (0 : ℝ) 1
  · simp only [b', hε1, ↓reduceDIte]
    apply hβ P.flow hP.concentrated P.conjugate ⟨sSup W, hIt (hWI hT)⟩ hr
    intro n
    have hts : (d : ℝ) < d + τ n * r ^ 2 := by nlinarith [hτ n]
    have hsT : (d : ℝ) + τ n * r ^ 2 < sSup I := by
      change sSup W + τ n * r ^ 2 < sSup I
      nlinarith [hτle n]
    obtain ⟨v, hvI, hsv⟩ := exists_lt_of_lt_csSup (show I.Nonempty from ⟨d, d.2⟩) hsT
    have hsI : (d : ℝ) + τ n * r ^ 2 ∈ I := hI.out d.2 hvI ⟨hts.le, hsv.le⟩
    refine ⟨⟨d + τ n * r ^ 2, hIt hsI⟩, by simp [d], ?_⟩
    exact hvar ⟨d + τ n * r ^ 2, hsI⟩ (hdepth.trans hts.le) hsT
  · have hε' : ε = 1 := by
      rcases hε with ⟨h0, h1⟩
      by_contra hne
      exact hε1 ⟨h0, lt_of_le_of_ne h1 hne⟩
    subst hε'
    simp only [b', hε1, ↓reduceDIte, Compactness.massDistribution_one]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)

section Varying
variable {I : ℕ → Set ℝ} {Iinf : Set ℝ}

/-- If every limit time lies eventually in the original intervals (one half of convergence by
pointwise eventual membership), every compact subset of the limit interval lies eventually in
the original intervals. -/
theorem eventually_subset_of_isCompact (hI : ∀ n, (I n).OrdConnected)
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n) {K : Set ℝ} (hK : IsCompact K)
    (hKI : K ⊆ Iinf) : ∀ᶠ n in atTop, K ⊆ I n := by
  rcases K.eq_empty_or_nonempty with hKe | hne
  · exact Eventually.of_forall fun n => hKe ▸ empty_subset _
  have hinf : sInf K ∈ K := hK.sInf_mem hne
  have hsup : sSup K ∈ K := hK.sSup_mem hne
  filter_upwards [hmem _ (hKI hinf), hmem _ (hKI hsup)] with n h₁ h₂
  intro t ht
  exact (hI n).out h₁ h₂ ⟨csInf_le hK.bddBelow ht, le_csSup hK.bddAbove ht⟩

/-- If every limit time lies eventually in the original intervals, whose tops are at most the
limit top, the original tops eventually exceed every number below the limit top. -/
theorem eventually_lt_sSup (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n) {x : ℝ} (hx : x < sSup Iinf)
    (hne : Iinf.Nonempty) : ∀ᶠ n in atTop, x < sSup (I n) := by
  obtain ⟨t, ht, hxt⟩ := exists_lt_of_lt_csSup hne hx
  filter_upwards [hmem t ht] with n hn
  exact hxt.trans_le (le_csSup ⟨sSup Iinf, fun _ hs => hsup n hs⟩ hn)

/-- **Eventual uniform bounds on a past window of the limit interval.** For original pairs
fully defined over intervals `I n` converging to `Iinf`, with tops at most `sSup Iinf`, and in
classes `F^{J n}_{I n}(H, V, b, r)` for arbitrary retained sets, every compact window
`[c, d] ⊆ Iinf` with `c ≤ d < sSup Iinf` has ONE depth `L`, ONE lower-bound function `b'` and
eventually the restricted original pairs lie in `F^{[c,d]}_{[c,d]}(H, V + H L, b', r)`. -/
theorem eventually_window_compactnessBounds {J : ℕ → Set ℝ} (hI : ∀ n, (I n).OrdConnected)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n) (hr : 0 < r)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (J n) H V b r) {c d : ℝ} (hcd : c ≤ d)
    (hW : Icc c d ⊆ Iinf) (hdT : d < sSup Iinf) :
    ∃ L : NNReal, ∃ b' : ℝ → ℝ, (∀ a ∈ Ioc (0 : ℝ) 1, 0 < b' a ∧ b' a ≤ 1) ∧
      ∀ᶠ n in atTop, ∃ h : Icc c d ⊆ I n,
        ((P n).restrict h).CompactnessBounds (Icc c d) H (V + H * L) b' r := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  set T := sSup Iinf
  let L : NNReal := Real.toNNReal ((T - c) / r ^ 2)
  have hL : (L : ℝ) * r ^ 2 = T - c := by
    rw [Real.coe_toNNReal _ (div_nonneg (by linarith) hr2.le), div_mul_cancel₀ _ hr2.ne']
  let gap : ℝ := (T - d) / (2 * r ^ 2)
  have hgap : 0 < gap := div_pos (by linarith) (by positivity)
  have hgr : gap * r ^ 2 = (T - d) / 2 := by
    simp only [gap]
    field_simp
  obtain ⟨b', hb', hwin⟩ := exists_uniform_past_window_bounds.{u} H V L hgap
  refine ⟨L, b', hb', ?_⟩
  have hne : Iinf.Nonempty := ⟨c, hW ⟨le_rfl, hcd⟩⟩
  filter_upwards [eventually_subset_of_isCompact hI hmem isCompact_Icc hW,
    eventually_lt_sSup hsup hmem (show (T + d) / 2 < T by linarith) hne] with n hn htop
  refine ⟨hn, ?_⟩
  have hsW : sSup (Icc c d) = d := csSup_Icc hcd
  have hbI : BddAbove (I n) := ⟨T, fun _ hs => hsup n hs⟩
  have hTn : sSup (I n) ≤ T :=
    csSup_le ⟨d, hn ⟨hcd, le_rfl⟩⟩ fun _ hs => hsup n hs
  exact hwin (hI n) hbI hr (P n) (hP n) (hfull n) hn (by rw [hsW]; exact ⟨hcd, le_rfl⟩)
    (by rw [hsW]; linarith) (by rw [hsW]; linarith)

/-- **Eventual bounds on a window reaching a retained top.** If the limit top `T` is a limit
time and the original pairs lie in `F^{Iinf ∩ {T}}_{I n}(H, V, b, r)`, then every window
`[c, T]` of the limit interval is eventually contained in the original intervals and the
restricted original pairs lie in `F^{[c,T]}_{[c,T]}(H, V, b, r)`, with the SAME constants. -/
theorem eventually_top_window_compactnessBounds (hI : ∀ n, (I n).OrdConnected)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) {c : ℝ}
    (hc : c ≤ sSup Iinf) (hW : Icc c (sSup Iinf) ⊆ Iinf) :
    ∀ᶠ n in atTop, ∃ h : Icc c (sSup Iinf) ⊆ I n,
      ((P n).restrict h).CompactnessBounds (Icc c (sSup Iinf)) H V b r := by
  filter_upwards [eventually_subset_of_isCompact hI hmem isCompact_Icc hW] with n hn
  refine ⟨hn, ?_⟩
  have hTn : sSup Iinf ∈ I n := hn ⟨hc, le_rfl⟩
  have hbI : BddAbove (I n) := ⟨sSup Iinf, fun _ hs => hsup n hs⟩
  have hsupn : sSup (I n) = sSup Iinf :=
    le_antisymm (csSup_le ⟨_, hTn⟩ fun _ hs => hsup n hs) (le_csSup hbI hTn)
  refine (hP n).restrict_of_sSup_eq (hI n) hbI hn (hn.trans (hfull n))
    (by rw [csSup_Icc hc, hsupn]) fun _ => ?_
  rw [hsupn]
  exact ⟨hW ⟨hc, le_rfl⟩, rfl⟩

end Varying
end Bamler.MetricFlowPair
