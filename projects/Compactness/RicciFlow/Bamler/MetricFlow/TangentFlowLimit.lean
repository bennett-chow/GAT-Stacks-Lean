/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointedPastConvergenceLimit
import RicciFlow.Bamler.MetricFlow.PointedPastConvergenceWithin
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow
/-! # Tangent flows of the limit
Journal Theorem 6.24. Let metric flow pairs `(𝒳ⁱ, μⁱ)` over an interval limit domain converge within
a correspondence on compact time-intervals, all flows being H-concentrated for one `H`, let `t∞` be
an actual time of every pair, and let `Q` be a tangent flow (journal Definition 6.22) of the limit
at a point `x∞ ∈ 𝒳^∞_{t∞}` along scales `λ_k`. Then there are points `xᵢ ∈ 𝒳ⁱ_{t∞}` converging
to `x∞` within the correspondence (journal Theorem 6.19), indices `kᵢ → ∞`, and ONE complete
separable correspondence of the rescaled pairs of the past `(𝒳^{i,-t∞,λ_{kᵢ}}, ν^{-t∞,λ_{kᵢ}}_{xᵢ})`
and of `Q` over `(-∞, 0]`, in which these rescaled pairs converge to `Q` on compact
time-intervals. The same statement covers tangent flows at infinity (`λ_k → 0`).

The proof follows the source. For every depth `T` and error `ε`, choose `k` with the `k`-th
rescaling of the limit pair `ε/2`-close to `Q` on `[-T, 0]`; then choose `i` with the pairs of the
pasts of `xᵢ` and `x∞`, restricted to `[t∞ - λ_k⁻² T, t∞]`, `λ_k⁻¹ ε/2`-close (the pointed past
pairs converge, `PointedPastConvergenceLimit`). The exact scaling law of the intrinsic distance and
the triangle inequality give distance at most `ε` on `[-T, 0]`. A diagonal choice and journal
Theorem 6.6 conclude.

**Source correction.** The printed proof requires the unrescaled pairs to be `λ_k² ε/2`-close. By
the exact scaling law `d_𝔽(X^{-T,λ}, Y^{-T,λ}) = λ d_𝔽(X, Y)` (`fDistance_shiftRescale`), the
correct requirement is `λ_k⁻¹ ε/2`; the argument is unaffected because `i` is chosen after `k`.

**Time domains.** A metric flow pair over an ambient interval `I` has its flow only on the actual
times, which are conull in `I` but may contain no interval at all. The journal's pairs of the
past are therefore the pairs `MetricFlowPair.pointedPast` over the closed pasts of the AMBIENT
intervals, and the tangent flow of the limit is `MetricFlowPair.IsTangentFlowAlong`: the
rescalings of the pair of the past of `x∞` converge to `Q` on the common windows, and the
rescaled missing AMBIENT times have vanishing local density (journal Remark 6.23 as amended in
the Inventiones text). For an interval limit domain this density condition forces the ambient
windows `[t∞ - λ_k⁻² T, t∞]` into the limit domain, and convergence on compact time-intervals
puts them eventually into the source ambient domains. So journal Theorem 6.24,
`ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow`, has exactly the
source hypotheses and no window hypothesis. The tangent flows of the limit pair are exactly the
tangent flows of the limit metric flow over its actual times
(`MetricFlowPair.isTangentFlowAlong_iff`, `TangentFlowFullWindow`), giving the literal source form
`ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_flow`; and they are
exactly the journal's convergence on the full windows `[-T, 0]` with the missing times charged to
the exceptional volume (`MetricFlowPair.isTangentFlowAlong_iff_isFullTangentAlong`).

**Whole-domain convergence.** The source assumes convergence within the correspondence on the
WHOLE limit domain (journal Definition 6.1, `ConvergesWithin`) over intervals. This does not put
every compact interval of the limit interval eventually into the source intervals: the sources may
miss a closed left endpoint of the limit interval, charged to the exceptional sets (the receiving
fixture `TangentFlowLimitEndpointExample`). It does put every window with room on the left and
ending at the actual time `t∞` eventually into the source intervals
(`ConvergesWithin.eventually_Icc_subset`), and the tangent windows always have room: the density
condition at depth `2T` puts `[t∞ - 2T/λ_k², t∞]` into the limit interval. So
`ConvergesWithin.exists_convergesWithinOnCompacts_tangentFlow` (and its literal flow form
`..._of_flow`) has exactly the source hypotheses: whole-domain convergence, interval ambient
domains, uniform H-concentration, `t∞` an actual time of every pair, and a tangent flow of the
limit. Its conclusion is that of the compact-interval theorem verbatim: the points `xᵢ → x∞`
converge on every compact interval of the closed hull `I none ∩ (-∞, t∞)` of the open past, with
the same retained set `J`, including the intervals that reach a closed left endpoint of `I none`
missed by the sources. The missing endpoint is harmless because journal Theorem 6.19 holds under
whole-domain convergence on the closed hull (`ConvergesWithin.exists_pointConvergesWithinIn`): its
proof needs only the within-distances on compact windows, never the inclusion of a window in the
source intervals (`PointRepresentation`). The smaller interior hull `interior (I none) ∩ (-∞, t∞)`
differs from the closed hull by at most that endpoint, a null set
(`Set.OrdConnected.interior_inter_Iio_ae_eq`), and is recovered by
`Correspondence.PointConvergesWithinIn.mono`. Both theorems are instances of the engine
`exists_convergesWithinOnCompacts_tangentFlow_of_pointedPast`, which needs only convergence of
the pairs of the past on the windows with room.

**Retired engine.** The earlier form, which requires whole windows of ACTUAL times in the limit
and source pairs and concludes for the pointed past pairs of the flows over their actual times,
is kept as
`ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_actual_windows`; it is
not journal Theorem 6.24. It is deprecated (since 2026-11-01) in favour of
`ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_flow`, which has the
same hypotheses without the two window hypotheses; the conclusion is stated for the pairs of the
past over the AMBIENT closed pasts, so the type differs, and the two conclusions are not
comparable. Its helpers `rescaledPastDomains`, `rescaledPastFamily` and
`fDistance_rescaledPointedPair_le`, used by nothing else, are deprecated with it (no replacement).
-/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

namespace Bamler.MetricFlowPair

variable {I₁ I₂ W₁ W₂ : Set ℝ}

/-- The intrinsic distance of two restrictions, of pairs over possibly different ambient time
sets, depends only on the common window. -/
theorem fDistance_restrict_congr_window (P : MetricFlowPair.{u} I₁) (Q : MetricFlowPair.{u} I₂)
    (hP₁ : W₁ ⊆ I₁) (hQ₁ : W₁ ⊆ I₂) (hP₂ : W₂ ⊆ I₁) (hQ₂ : W₂ ⊆ I₂) (h : W₁ = W₂)
    (J : Set ℝ) :
    fDistance (P.restrict hP₁) (Q.restrict hQ₁) J =
      fDistance (P.restrict hP₂) (Q.restrict hQ₂) J := by
  subst h
  rfl

end Bamler.MetricFlowPair

namespace Bamler.MetricFlow
open MetricFlowPair

section Estimate

variable {I₁ I₂ : Set ℝ} (F₁ : MetricFlow.{u} I₁) (F₂ : MetricFlow.{u} I₂) {t : ℝ}
  (h₁ : t ∈ I₁) (h₂ : t ∈ I₂) (x₁ : F₁.Slice ⟨t, h₁⟩) (x₂ : F₂.Slice ⟨t, h₂⟩)

/-- **The rescaling estimate of the deprecated engine**
`ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_actual_windows`, for
pairs of the past over the ACTUAL times (the proof of journal Theorem 6.24 uses the ambient form
`fDistance_shiftRescale_restrict_le`); deprecated since 2026-11-01, with no replacement. If the
window `[t - T/λ², t]` lies in both time domains, the distance on `[-T, 0]` of the rescaled pair
of the past of `x₁` from a pair `Q` over `(-∞, 0]` is at most `λ` times the distance of the pairs
of the pasts of `x₁` and `x₂` on the window, plus the tangent distance of `x₂` at scale `λ` and
depth `T`. The factor is `λ` (the exact scaling law), not the printed `λ²`. -/
theorem fDistance_rescaledPointedPair_le (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (c : ℝ≥0)
    [NeZero c] {T : ℝ} (hW₁ : Icc (t - T / (c : ℝ) ^ 2) t ⊆ I₁)
    (hW₂ : Icc (t - T / (c : ℝ) ^ 2) t ⊆ I₂) :
    fDistance ((F₁.rescaledPointedPair ⟨t, h₁⟩ x₁ c).restrict
        (Icc_subset_shiftTimes (c := c) (T := t) T fun _ hs => ⟨hW₁ hs, hs.2⟩))
        (Q.restrict fun _ hs => hs.2) ∅ ≤
      c * fDistance ((F₁.pointedPastPair ⟨t, h₁⟩ x₁).restrict fun _ hs => ⟨hW₁ hs, hs.2⟩)
          ((F₂.pointedPastPair ⟨t, h₂⟩ x₂).restrict fun _ hs => ⟨hW₂ hs, hs.2⟩) ∅ +
        F₂.tangentDistance ⟨t, h₂⟩ x₂ Q c T := by
  have hR₂ : Icc (-T) 0 ⊆ parabolicTimes (I₂ ∩ Iic t) c (-((c : ℝ) ^ 2 * t)) :=
    Icc_subset_shiftTimes (c := c) (T := t) T fun _ hs => ⟨hW₂ hs, hs.2⟩
  refine (fDistance_triangle _ ((F₂.rescaledPointedPair ⟨t, h₂⟩ x₂ c).restrict hR₂) _ ∅).trans
    (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · have hs := fDistance_shiftRescale c
      ((F₁.pointedPastPair ⟨t, h₁⟩ x₁).restrict fun _ hs => ⟨hW₁ hs, hs.2⟩)
      ((F₂.pointedPastPair ⟨t, h₂⟩ x₂).restrict fun _ hs => ⟨hW₂ hs, hs.2⟩) t ∅
    rw [image_empty] at hs
    rw [← hs]
    have hw₁ : Icc (t - T / (c : ℝ) ^ 2) t ⊆ I₁ ∩ Iic t := fun _ hs => ⟨hW₁ hs, hs.2⟩
    have hw₂ : Icc (t - T / (c : ℝ) ^ 2) t ⊆ I₂ ∩ Iic t := fun _ hs => ⟨hW₂ hs, hs.2⟩
    exact fDistance_restrict_congr_window _ _ _ _ (parabolicTimes_mono hw₁)
      (parabolicTimes_mono hw₂) (shiftTimes_Icc T).symm ∅
  · exact fDistance_restrict_congr_window _ _ _ _ _ _ (tangentWindow_eq_Icc (c := c) hW₂).symm ∅

end Estimate

section Family

variable {J : ℕ → Set ℝ}

/-- The ambient domains of rescaled pairs of the past: the rescaled closed pasts at the source
indices, and the tangent domain `(-∞, 0]` at the limit index. Used only by the deprecated engine
`…_of_actual_windows`; deprecated since 2026-11-01, with no replacement. -/
def rescaledPastDomains (t₀ : ∀ n, J n) (c : ℕ → ℝ≥0) : Option ℕ → Set ℝ
  | none => Iic 0
  | some n => parabolicTimes (J n ∩ Iic (t₀ n : ℝ)) (c n) (-((c n : ℝ) ^ 2 * t₀ n))

/-- The rescaled pairs of the past `(𝒳^{n,-t₀,λ_n}, ν^{-t₀,λ_n}_{x_n})` of points of a sequence of
flows, with a pair over `(-∞, 0]` at the limit index. Used only by the deprecated engine
`…_of_actual_windows`; deprecated since 2026-11-01, with no replacement. -/
def rescaledPastFamily (F : ∀ n, MetricFlow.{u} (J n)) (t₀ : ∀ n, J n)
    (x : ∀ n, (F n).Slice (t₀ n)) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (c : ℕ → ℝ≥0)
    [∀ n, NeZero (c n)] : ∀ o, MetricFlowPair.{u} (rescaledPastDomains t₀ c o)
  | none => Q
  | some n => (F n).rescaledPointedPair (t₀ n) (x n) (c n)

end Family

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **Deprecated engine with whole ACTUAL windows (not journal Theorem 6.24).** Superseded by
`ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_flow` (the same
hypotheses without `hW` and `hWs`, concluding for the pairs of the past over the AMBIENT closed
pasts; the two conclusions are not comparable, R-HY6F's probe P2) and by
`exists_convergesWithinOnCompacts_tangentFlow`; deprecated since 2026-11-01, and kept with its
statement unchanged. Let metric flow pairs over an interval limit
domain converge within a correspondence on compact time-intervals, uniformly over `J`, all flows
being H-concentrated for one `H`, and let `t` be an actual time of every pair. Let `Q` be a
tangent flow of the limit FLOW at `x ∈ 𝒳^∞_t` along scales `λ_k` (journal Definition 6.22 for the
flow over its actual times; `λ_k → ∞` or `λ_k → 0` alike), and assume, BEYOND the source, that for
every depth `T > 0`, eventually in `k` the window `[t - T/λ_k², t]` lies in the limit ACTUAL
times, and eventually in `k` it eventually lies in the source ACTUAL times. Then there
are points `xs` of the source slices at `t` converging to `x` within the correspondence, indices
`κ n → ∞`, and ONE complete separable correspondence over `(-∞, 0]` of the rescaled pairs of the
past `(𝒳^{n,-t,λ_{κ n}}, ν^{-t,λ_{κ n}}_{xs n})` and of `Q`, containing the entire actual domain of
`Q`, in which the rescaled pairs converge to `Q` on compact time-intervals. -/
theorem ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_actual_windows
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    {x : (P none).flow.Slice ⟨t, ht none⟩} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).flow.IsTangentFlowAlong ⟨t, ht none⟩ x Q scale)
    (hW : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, Icc (t - T / (scale k : ℝ) ^ 2) t ⊆ (P none).times)
    (hWs : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      Icc (t - T / (scale k : ℝ) ^ 2) t ⊆ (P (some n)).times) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
        ∃ D : Correspondence.{u, u} (fun o => (rescaledPastFamily (fun n => (P (some n)).flow)
            (fun n => ⟨t, ht (some n)⟩) (fun n => xs (some n)) Q (fun n => scale (κ n)) o).flow)
            (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = Q.times ∧
          ConvergesWithinOnCompacts (rescaledPastFamily (fun n => (P (some n)).flow)
            (fun n => ⟨t, ht (some n)⟩) (fun n => xs (some n)) Q (fun n => scale (κ n))) D ∅ := by
  classical
  obtain ⟨xs, hxs, hpt, hpast⟩ := h.exists_tendsto_fDistance_pointedPastPair hI hH ht x
  refine ⟨xs, hxs, hpt, ?_⟩
  subst hxs
  -- depths and errors of the stages
  let T : ℕ → ℝ := fun m => (m : ℝ) + 1
  have hT (m : ℕ) : 0 < T m := by positivity
  let δ : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (1 / ((m : ℝ) + 1))
  have hδ (m : ℕ) : 0 < δ m := ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat
  have hδtend : Tendsto δ atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  -- the scale of each stage: the limit pair is `δ/2`-close to `Q` on `[-T, 0]`
  have hk (m : ℕ) : ∃ k, m ≤ k ∧
      (P none).flow.tangentDistance ⟨t, ht none⟩ (xs none) Q (scale k) (T m) < δ m / 2 ∧
      Icc (t - T m / (scale k : ℝ) ^ 2) t ⊆ (P none).times ∧
      ∀ᶠ n in atTop, Icc (t - T m / (scale k : ℝ) ^ 2) t ⊆ (P (some n)).times :=
    ((eventually_ge_atTop m).and (((hQ.2.1 (T m) (hT m)).eventually
      (gt_mem_nhds (ENNReal.half_pos (hδ m).ne'))).and
        ((hW (T m) (hT m)).and (hWs (T m) (hT m))))).exists
  choose kk hkk using hk
  -- the source indices of each stage: the rescaled source pairs are `δ`-close to `Q`
  have hN (m : ℕ) : ∃ N, ∀ n ≥ N, ∃ hR : Icc (-T m) 0 ⊆
      parabolicTimes ((P (some n)).times ∩ Iic t) (scale (kk m)) (-((scale (kk m) : ℝ) ^ 2 * t)),
      fDistance (((P (some n)).flow.rescaledPointedPair ⟨t, ht (some n)⟩ (xs (some n))
        (scale (kk m))).restrict hR) (Q.restrict fun _ hs => hs.2) ∅ < δ m := by
    set c := scale (kk m)
    have hc : (0 : ℝ) < (c : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (NeZero.ne c))) 2
    have hat : t - T m / (c : ℝ) ^ 2 < t := sub_lt_self _ (div_pos (hT m) hc)
    have hε : 0 < δ m / 2 / (c : ℝ≥0∞) :=
      ENNReal.div_pos (ENNReal.half_pos (hδ m).ne').ne' ENNReal.coe_ne_top
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hpast _ hat (hkk m).2.2.1 (hkk m).2.2.2 _ hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn', hd⟩ := hN n hn
    have hW₁ : Icc (t - T m / (c : ℝ) ^ 2) t ⊆ (P (some n)).times := fun _ hs => (hn' hs).1
    refine ⟨Icc_subset_shiftTimes (c := c) (T := t) (T m) fun _ hs => ⟨hW₁ hs, hs.2⟩, ?_⟩
    refine (fDistance_rescaledPointedPair_le (P (some n)).flow (P none).flow (ht (some n))
      (ht none) (xs (some n)) (xs none) Q c hW₁ (hkk m).2.2.1).trans_lt ?_
    refine (ENNReal.add_lt_add ?_ (hkk m).2.1).trans_eq (ENNReal.add_halves (δ m))
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (NeZero.ne c)))
      (Or.inl ENNReal.coe_ne_top)).mp hd
  choose N hN using hN
  -- the diagonal choice of stages
  let φ (n : ℕ) : ℕ := Nat.findGreatest (fun m => N m ≤ n) n
  have hφN (n : ℕ) (hn : N 0 ≤ n) : N (φ n) ≤ n :=
    Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn
  have hφ : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨max M (N M), fun n hn =>
      Nat.le_findGreatest (P := fun m => N m ≤ n) ((le_max_left _ _).trans hn)
        ((le_max_right _ _).trans hn)⟩
  let κ : ℕ → ℕ := fun n => kk (φ n)
  have hκ : Tendsto κ atTop atTop :=
    tendsto_atTop_mono (fun n => (hkk (φ n)).1) hφ
  refine ⟨κ, hκ, ?_⟩
  -- journal Theorem 6.6
  refine exists_convergesWithinOnCompacts _ (ordConnected_Iic : (Iic (0 : ℝ)).OrdConnected) ∅
    fun a b hab ε hε => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hδtend.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop ⌈-a⌉₊))
  filter_upwards [hφ.eventually_ge_atTop M, eventually_ge_atTop (N 0)] with n hn hn0
  obtain ⟨hR, hd⟩ := hN (φ n) n (hφN n hn0)
  obtain ⟨hδε, hma⟩ := hM (φ n) hn
  have hsub : Icc a b ⊆ Icc (-T (φ n)) 0 := fun s hs => by
    refine ⟨?_, hab hs⟩
    have : -a ≤ T (φ n) := by
      have h₁ := Nat.le_ceil (-a)
      have h₂ : ((⌈-a⌉₊ : ℕ) : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hma
      simp only [T]
      linarith
    linarith [hs.1]
  refine ⟨hsub.trans hR, ?_⟩
  exact ((fDistance_restrict_le_of_subset _ Q hR (fun _ hs => hs.2) hsub measurableSet_Icc
    ∅).trans_lt hd).trans hδε

section Ambient

/-- **The rescaling estimate** in the proof of journal Theorem 6.24, for pairs over ambient time
sets `K₁`, `K₂`. If the AMBIENT window `[t - T/λ², t]` lies in both ambient time sets, the
distance on `[-T, 0]` of the rescaling `R₁^{-t,λ}` from a pair `Q` over `(-∞, 0]` is at most `λ`
times the distance of `R₁` and `R₂` on the window, plus the tangent distance of `R₂` at scale `λ`
and depth `T`. -/
theorem fDistance_shiftRescale_restrict_le {K₁ K₂ : Set ℝ} (R₁ : MetricFlowPair.{u} K₁)
    (R₂ : MetricFlowPair.{u} K₂) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (t : ℝ) (c : ℝ≥0)
    [NeZero c] {T : ℝ} (hW₁ : Icc (t - T / (c : ℝ) ^ 2) t ⊆ K₁)
    (hW₂ : Icc (t - T / (c : ℝ) ^ 2) t ⊆ K₂) :
    fDistance ((R₁.shiftRescale t c).restrict (Icc_subset_shiftTimes (c := c) (T := t) T hW₁))
        (Q.restrict fun _ hs => hs.2) ∅ ≤
      c * fDistance (R₁.restrict hW₁) (R₂.restrict hW₂) ∅ + R₂.pastTangentDistance t Q c T := by
  have hR₂ : Icc (-T) 0 ⊆ parabolicTimes K₂ c (-((c : ℝ) ^ 2 * t)) :=
    Icc_subset_shiftTimes (c := c) (T := t) T hW₂
  refine (fDistance_triangle _ ((R₂.shiftRescale t c).restrict hR₂) _ ∅).trans
    (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · have hs := fDistance_shiftRescale c (R₁.restrict hW₁) (R₂.restrict hW₂) t ∅
    rw [image_empty] at hs
    rw [← hs]
    exact fDistance_restrict_congr_window _ _ _ _ (parabolicTimes_mono hW₁)
      (parabolicTimes_mono hW₂) (shiftTimes_Icc T).symm ∅
  · exact fDistance_restrict_congr_window _ _ _ _ _ _ (pastWindow_eq_Icc (c := c) hW₂).symm ∅

/-- **Journal Theorem 6.24 from convergence of the pairs of the past** (the engine of
`exists_convergesWithinOnCompacts_tangentFlow` and of its whole-domain form). Let `t` be an
actual time of pairs over ambient time sets with an interval limit domain, let `xs` be points of
their slices at `t`, and let `Q` be a tangent flow of the limit pair at `xs none` along scales
`λ_k` (`MetricFlowPair.IsTangentFlowAlong`). Assume that on every window `[a, t]` of the limit
interval with `a < t` and room `a' < a` in the limit interval, the pairs of the past of the
points `xs`, restricted to the window, eventually exist and converge to the pair of the past of
`xs none` in the intrinsic distance. Then there are indices `κ n → ∞` and ONE complete separable
correspondence over `(-∞, 0]` of the rescaled pairs of the past `(𝒳^{n,-t,λ_{κ n}},
ν^{-t,λ_{κ n}}_{xs n})` and of `Q`, containing the entire actual domain of `Q`, in which the
rescaled pairs converge to `Q` on compact time-intervals. -/
theorem exists_convergesWithinOnCompacts_tangentFlow_of_pointedPast (hI : (I none).OrdConnected)
    {t : ℝ} (ht : ∀ o, t ∈ (P o).times) (xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).IsTangentFlowAlong ⟨t, ht none⟩ (xs none) Q scale)
    (hpast : ∀ a < t, (∃ a' < a, a' ∈ I none) → ∀ ha : Icc a t ⊆ I none, ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ n in atTop, ∃ hn : Icc a t ⊆ I (some n) ∩ Iic t,
        fDistance (((P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))).restrict hn)
          (((P none).pointedPast ⟨t, ht none⟩ (xs none)).restrict fun _ hs => ⟨ha hs, hs.2⟩)
          ∅ < ε) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
      ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
          (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
          (fun n => scale (κ n)) o).flow) (Iic 0),
        (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
        D.times none = Q.times ∧
        ConvergesWithinOnCompacts (rescaledPairFamily
          (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
          (fun n => scale (κ n))) D ∅ := by
  classical
  -- the density condition forces the ambient windows into the limit interval
  have hW := IsTangentFlowAlong.eventually_Icc_subset hQ hI
  -- depths and errors of the stages
  let T : ℕ → ℝ := fun m => (m : ℝ) + 1
  have hT (m : ℕ) : 0 < T m := by positivity
  let δ : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (1 / ((m : ℝ) + 1))
  have hδ (m : ℕ) : 0 < δ m := ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat
  have hδtend : Tendsto δ atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  -- the scale of each stage: the limit pair is `δ/2`-close to `Q` on `[-T, 0]`, and the window
  -- of depth `2T` lies in the limit interval, giving the window of depth `T` room on the left
  have hk (m : ℕ) : ∃ k, m ≤ k ∧
      ((P none).pointedPast ⟨t, ht none⟩ (xs none)).pastTangentDistance t Q (scale k) (T m) <
        δ m / 2 ∧ Icc (t - 2 * T m / (scale k : ℝ) ^ 2) t ⊆ I none :=
    ((eventually_ge_atTop m).and (((hQ.2.1 (T m) (hT m)).eventually
      (gt_mem_nhds (ENNReal.half_pos (hδ m).ne'))).and (hW (2 * T m) (by positivity)))).exists
  choose kk hkk using hk
  -- the source indices of each stage: the rescaled source pairs are `δ`-close to `Q`
  have hN (m : ℕ) : ∃ N, ∀ n ≥ N, ∃ hR : Icc (-T m) 0 ⊆
      parabolicTimes (I (some n) ∩ Iic t) (scale (kk m)) (-((scale (kk m) : ℝ) ^ 2 * t)),
      fDistance ((((P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))).shiftRescale t
        (scale (kk m))).restrict hR) (Q.restrict fun _ hs => hs.2) ∅ < δ m := by
    set c := scale (kk m)
    have hc : (0 : ℝ) < (c : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (NeZero.ne c))) 2
    have hTc : 0 < T m / (c : ℝ) ^ 2 := div_pos (hT m) hc
    have hat : t - T m / (c : ℝ) ^ 2 < t := sub_lt_self _ hTc
    have hroom : t - 2 * T m / (c : ℝ) ^ 2 < t - T m / (c : ℝ) ^ 2 := by
      rw [mul_div_assoc]
      linarith
    have hwin : Icc (t - T m / (c : ℝ) ^ 2) t ⊆ I none :=
      (Icc_subset_Icc_left hroom.le).trans (hkk m).2.2
    have hε : 0 < δ m / 2 / (c : ℝ≥0∞) :=
      ENNReal.div_pos (ENNReal.half_pos (hδ m).ne').ne' ENNReal.coe_ne_top
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpast _ hat
      ⟨_, hroom, (hkk m).2.2 ⟨le_rfl, by linarith⟩⟩ hwin _ hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn', hd⟩ := hN n hn
    refine ⟨Icc_subset_shiftTimes (c := c) (T := t) (T m) hn', ?_⟩
    refine (fDistance_shiftRescale_restrict_le
      ((P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n)))
      ((P none).pointedPast ⟨t, ht none⟩ (xs none)) Q t c hn'
      (fun _ hs => ⟨hwin hs, hs.2⟩)).trans_lt ?_
    refine (ENNReal.add_lt_add ?_ (hkk m).2.1).trans_eq (ENNReal.add_halves (δ m))
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (NeZero.ne c)))
      (Or.inl ENNReal.coe_ne_top)).mp hd
  choose N hN using hN
  -- the diagonal choice of stages
  let φ (n : ℕ) : ℕ := Nat.findGreatest (fun m => N m ≤ n) n
  have hφN (n : ℕ) (hn : N 0 ≤ n) : N (φ n) ≤ n :=
    Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn
  have hφ : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨max M (N M), fun n hn =>
      Nat.le_findGreatest (P := fun m => N m ≤ n) ((le_max_left _ _).trans hn)
        ((le_max_right _ _).trans hn)⟩
  let κ : ℕ → ℕ := fun n => kk (φ n)
  have hκ : Tendsto κ atTop atTop :=
    tendsto_atTop_mono (fun n => (hkk (φ n)).1) hφ
  refine ⟨κ, hκ, ?_⟩
  -- journal Theorem 6.6
  refine exists_convergesWithinOnCompacts _ (ordConnected_Iic : (Iic (0 : ℝ)).OrdConnected) ∅
    fun a b hab ε hε => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hδtend.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop ⌈-a⌉₊))
  filter_upwards [hφ.eventually_ge_atTop M, eventually_ge_atTop (N 0)] with n hn hn0
  obtain ⟨hR, hd⟩ := hN (φ n) n (hφN n hn0)
  obtain ⟨hδε, hma⟩ := hM (φ n) hn
  have hsub : Icc a b ⊆ Icc (-T (φ n)) 0 := fun s hs => by
    refine ⟨?_, hab hs⟩
    have : -a ≤ T (φ n) := by
      have h₁ := Nat.le_ceil (-a)
      have h₂ : ((⌈-a⌉₊ : ℕ) : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hma
      simp only [T]
      linarith
    linarith [hs.1]
  refine ⟨hsub.trans hR, ?_⟩
  exact ((fDistance_restrict_le_of_subset _ Q hR (fun _ hs => hs.2) hsub measurableSet_Icc
    ∅).trans_lt hd).trans hδε

/-- **Journal Theorem 6.24.** Let metric flow pairs over an interval limit domain converge within
a correspondence on compact time-intervals, uniformly over `J`, all flows being H-concentrated for
one `H`, and let `t` be an actual time of every pair. Let `Q` be a tangent flow of the limit pair
at `x ∈ 𝒳^∞_t` along scales `λ_k` (journal Definition 6.22 for the pair of the past over the
closed past of the AMBIENT limit interval, `MetricFlowPair.IsTangentFlowAlong`; `λ_k → ∞` or
`λ_k → 0` alike). Then there are points `xs` of the source slices at `t` converging to `x` within
the correspondence, indices `κ n → ∞`, and ONE complete separable correspondence over `(-∞, 0]`
of the rescaled pairs of the past `(𝒳^{n,-t,λ_{κ n}}, ν^{-t,λ_{κ n}}_{xs n})` (over the rescaled
closed pasts of the AMBIENT source time sets) and of `Q`, containing the entire actual domain of
`Q`, in which the rescaled pairs converge to `Q` on compact time-intervals. No window of actual
times is assumed: the actual times need not contain any interval. -/
theorem ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    {x : (P none).flow.Slice ⟨t, ht none⟩} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).IsTangentFlowAlong ⟨t, ht none⟩ x Q scale) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
        ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = Q.times ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n))) D ∅ := by
  obtain ⟨xs, hxs, hpt, hpast⟩ := h.exists_tendsto_fDistance_pointedPast hI hH ht x
  subst hxs
  exact ⟨xs, rfl, hpt, exists_convergesWithinOnCompacts_tangentFlow_of_pointedPast hI ht xs hQ
    fun a hat _ ha ε hε => hpast a hat ha ε hε⟩

/-- **Journal Theorem 6.24 for tangent flows at a point.** As
`exists_convergesWithinOnCompacts_tangentFlow`, for scales `λ_k → ∞`; the scales `λ_{κ n}` of the
rescalings tend to infinity. -/
theorem ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlowAt
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    {x : (P none).flow.Slice ⟨t, ht none⟩} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).IsTangentFlowAlong ⟨t, ht none⟩ x Q scale)
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ Tendsto (fun n => (scale (κ n) : ℝ)) atTop atTop ∧
        ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = Q.times ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n))) D ∅ := by
  obtain ⟨xs, hxs, hpt, κ, hκ, D, hD⟩ := h.exists_convergesWithinOnCompacts_tangentFlow hI hH ht hQ
  exact ⟨xs, hxs, hpt, κ, hκ, hscale.comp hκ, D, hD⟩

/-- **Journal Theorem 6.24 for tangent flows at infinity.** As
`exists_convergesWithinOnCompacts_tangentFlow`, for scales `λ_k → 0`; the scales `λ_{κ n}` of the
rescalings tend to zero. (The density condition then forces the limit ambient interval to contain
the whole past `(-∞, t]`.) -/
theorem ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlowAtInfinity
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    {x : (P none).flow.Slice ⟨t, ht none⟩} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).IsTangentFlowAlong ⟨t, ht none⟩ x Q scale)
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop (𝓝 0)) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ Tendsto (fun n => (scale (κ n) : ℝ)) atTop (𝓝 0) ∧
        ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = Q.times ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n))) D ∅ := by
  obtain ⟨xs, hxs, hpt, κ, hκ, D, hD⟩ := h.exists_convergesWithinOnCompacts_tangentFlow hI hH ht hQ
  exact ⟨xs, hxs, hpt, κ, hκ, hscale.comp hκ, D, hD⟩

/-- **Journal Theorem 6.24, from convergence on the whole limit domain** (journal Definition 6.1,
as in the source). Let metric flow pairs over intervals converge within a correspondence on the
whole limit domain, uniformly over `J`, all flows being H-concentrated for one `H`, and let `t` be
an actual time of every pair. Let `Q` be a tangent flow of the limit pair at `x ∈ 𝒳^∞_t` along
scales `λ_k` (journal Definition 6.22 for the pair of the past over the closed past of the AMBIENT
limit interval, `MetricFlowPair.IsTangentFlowAlong`; `λ_k → ∞` or `λ_k → 0` alike). Then there
are points `xs` of the source slices at `t` converging to `x` within the correspondence, uniformly
over the same `J`, on the compact intervals of the closed hull `I none ∩ (-∞, t)` of the open
past, indices `κ n → ∞`, and ONE complete separable correspondence over `(-∞, 0]` of the rescaled
pairs of the past `(𝒳^{n,-t,λ_{κ n}}, ν^{-t,λ_{κ n}}_{xs n})` and of `Q`, containing the entire
actual domain of `Q`, in which the rescaled pairs converge to `Q` on compact time-intervals. No
compact interval of the limit interval is assumed to lie eventually in the source intervals, and
no window of actual times is assumed; the conclusion is that of
`ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow` verbatim. A closed left
endpoint of the limit interval missed by the sources is harmless. -/
theorem ConvergesWithin.exists_convergesWithinOnCompacts_tangentFlow
    (h : ConvergesWithin P C J) (hI : ∀ o, (I o).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    {x : (P none).flow.Slice ⟨t, ht none⟩} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).IsTangentFlowAlong ⟨t, ht none⟩ x Q scale) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
        ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = Q.times ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n))) D ∅ := by
  obtain ⟨xs, hxs, hpt, hpast⟩ := h.exists_tendsto_fDistance_pointedPast hI hH ht x
  subst hxs
  exact ⟨xs, rfl, hpt,
    exists_convergesWithinOnCompacts_tangentFlow_of_pointedPast (hI none) ht xs hQ hpast⟩

/-- **Journal Theorem 6.24 from convergence on the whole limit domain, for a tangent flow of the
limit METRIC FLOW**, literally as in the source: `Q` is a tangent flow (journal Definition 6.22) of
the limit flow `𝒳^∞` over its actual times at `x`. This is the same hypothesis as a tangent flow of
the limit pair (`MetricFlowPair.isTangentFlowAlong_iff`), so the conclusion of
`ConvergesWithin.exists_convergesWithinOnCompacts_tangentFlow` holds. -/
theorem ConvergesWithin.exists_convergesWithinOnCompacts_tangentFlow_of_flow
    (h : ConvergesWithin P C J) (hI : ∀ o, (I o).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    {x : (P none).flow.Slice ⟨t, ht none⟩} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).flow.IsTangentFlowAlong ⟨t, ht none⟩ x Q scale) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
        ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = Q.times ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n))) D ∅ :=
  h.exists_convergesWithinOnCompacts_tangentFlow hI hH ht (isTangentFlowAlong_iff.mpr hQ)

/-- **Journal Theorem 6.24, for a tangent flow of the limit METRIC FLOW**, literally as in the
source: `Q` is a tangent flow (journal Definition 6.22) of the limit flow `𝒳^∞` over its actual
times at `x`. This is the same hypothesis as a tangent flow of the limit pair
(`MetricFlowPair.isTangentFlowAlong_iff`), so the conclusion of
`exists_convergesWithinOnCompacts_tangentFlow` holds. -/
theorem ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_flow
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    {x : (P none).flow.Slice ⟨t, ht none⟩} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).flow.IsTangentFlowAlong ⟨t, ht none⟩ x Q scale) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
        ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = Q.times ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))) t Q
            (fun n => scale (κ n))) D ∅ :=
  h.exists_convergesWithinOnCompacts_tangentFlow hI hH ht (isTangentFlowAlong_iff.mpr hQ)

end Ambient

/- The engine with whole ACTUAL windows is deprecated here, after its replacement is declared. -/
attribute [deprecated ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_flow
  +typeChanged (since := "2026-11-01")]
  ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_actual_windows

end Bamler.MetricFlowPair

/- The helpers of the deprecated engine, used by nothing else, are deprecated after it is
declared. They have no replacement. -/
attribute [deprecated "used only by the deprecated engine \
    `ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlow_of_actual_windows`; \
    no replacement" (since := "2026-11-01")]
  Bamler.MetricFlow.fDistance_rescaledPointedPair_le Bamler.MetricFlow.rescaledPastDomains
  Bamler.MetricFlow.rescaledPastFamily
