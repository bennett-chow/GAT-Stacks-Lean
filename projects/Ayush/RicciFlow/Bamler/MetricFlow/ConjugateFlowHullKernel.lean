/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowHullStrict
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactness
/-! # Compactness of sequences of points on the compact intervals of the interval domain
Journal Theorem 6.20 (Bamler, Invent. Math. 233, 2023, pp. 1219–1221), with the compact
intervals of journal Definition 6.7 in (6.30) taken in the interval domain. Let metric flow
pairs over an interval limit domain `I none` converge within a correspondence on compact
time-intervals, uniformly over `J`, all flows being `H`-concentrated, and let points at times
`ts n → tlim` stay within primal transport distance `D` of the distinguished conjugate heat
flows, the limit time `tlim` lying in `I none`. If `I none` has a time before `tlim`, then along
a subsequence there is a conjugate heat flow on the open past of `tlim` in the limit flow with
variance at most `H (tlim - s)` (journal (6.29)), and the backward kernel flows of the points on
their open pasts converge to it on every compact interval of `I none ∩ Iio tlim` (journal
(6.30)), not only on the compact intervals of the conull time set `(P none).times ∩ Iio tlim`.
As in the journal, `tlim` need not be a time of the limit pair; the form with an actual limit
time is `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_onCompactsIn_of_mem_times`.

The proof is the proof of `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed`, with
journal Theorem 6.13 at each time `T k ↗ tlim` in its hull form on `I none ∩ Iic (T k)`.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Journal Theorem 6.13 at a time `T` embedded for every index of the reindexed correspondence,
on the compact intervals of the interval domain: backward kernel rows at `T` converging strictly
to a probability of finite variance generate flows on the closed pasts of `T` converging within
the reindexed correspondence on every compact interval of `I none ∩ Iic T`, uniformly over the
retained times not after `T`. -/
theorem conjugateFlowConvergesWithinOnCompactsIn_terminalRows (hI : (I none).OrdConnected)
    {g : ℕ → ℕ} {L : Set ℝ}
    (h : ConvergesWithinOnCompacts (fun o => P (o.map g)) (C.reindex (Option.map g)) L)
    (ts : ∀ n, (P (some n)).times) (x : ∀ n, (P (some n)).flow.Slice (ts n)) {T : ℝ}
    (hTL : T ∈ L) (hT : ∀ o, T ∈ (C.reindex (Option.map g)).times o)
    (hTt : ∀ n, T ≤ (ts (g n) : ℝ))
    (ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩))
    (hρ : KernelRowsTendsto C ts x (hT none) g ρ)
    (hvar : metricVariance ρ.toMeasure ρ.toMeasure ≠ ∞) :
    ConjugateFlowConvergesWithinOnCompactsIn (C.reindex (Option.map g))
      (fun o => (P (o.map g)).times ∩ Iic T) (fun _ => inter_subset_left)
      ((C.reindex (Option.map g)).terminalFlow hT (terminalRows C ts x g hT hTt ρ))
      (L ∩ Iic T) (I none ∩ Iic T) := by
  obtain ⟨x₀, hx₀⟩ := exists_wassersteinOnePrimal_dirac_ne_top_of_metricVariance_ne_top ρ hvar
  refine h.conjugateFlowConvergesWithinOnCompactsIn_terminalFlow hI hT hTL _ ?_ (x₀ := x₀) hx₀
  rw [StrictlyConvergesWithin, ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [hρ ε hε] with n hn
  exact hn (hT (some n)) (hTt n)

/-- The window step of journal (6.30) on the compact intervals of a hull `K`. Convergence of the
flows generated at `T` on the closed pasts, on the compact intervals of `K`, gives on a compact
window of `K` before `T` convergence of the backward kernel flows of the points on their open
pasts to any conjugate heat flow on the open past of the limit time that agrees before `T` with
the limit flow generated at `T`, uniformly over the window part of `J`, provided that part
consists of times of the limit pair. The limit time `τ none` is any real number after `T`. -/
theorem conjugateFlowConvergesWithin_kernelFlows_of_onCompactsIn {g : ℕ → ℕ} {L J K : Set ℝ}
    (ts : ∀ n, (P (some n)).times) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {τ : Option ℕ → ℝ} (hτ : ∀ n, τ (some n) = ts n) {T : ℝ}
    (hT : ∀ o, T ∈ (C.reindex (Option.map g)).times o) (hTt : ∀ n, T < (ts (g n) : ℝ))
    (hTtn : T < τ none)
    (ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩))
    (hconv : ConjugateFlowConvergesWithinOnCompactsIn (C.reindex (Option.map g))
      (fun o => (P (o.map g)).times ∩ Iic T) (fun _ => inter_subset_left)
      ((C.reindex (Option.map g)).terminalFlow hT
        (terminalRows C ts x g hT (fun n => (hTt n).le) ρ)) (L ∩ Iic T) K)
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow)
    (hμ : ∀ s (hs : s ∈ (P none).times ∩ Iio (τ none)) (hsT : s ≤ T),
      (μ.probability ⟨s, hs⟩).toMeasure = (P none).flow.kernel ⟨s, hs.1⟩
        ⟨T, C.subset_domain none (hT none)⟩ hsT ∘ₘ ρ.toMeasure)
    {a b : ℝ} (hab : Icc a b ⊆ K) (habT : Icc a b ⊆ Iic T) (hJ : J ∩ Icc a b ⊆ L ∩ A)
    (hJP : J ∩ Icc a b ⊆ (P none).times) :
    ConjugateFlowConvergesWithin
      ((C.reindex (Option.map g)).restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A))
      (fun o => (P (o.map g)).times ∩ Iio (τ (o.map g))) (fun _ => inter_subset_left)
      (fun o => kernelFlows ts x hτ μ (o.map g)) (J ∩ Icc a b) := by
  have h1 := hconv a b hab
  refine ConjugateFlowConvergesWithin.restrictWindow (C.reindex (Option.map g))
    (A' := A ∩ Icc a b) (W := Icc a b) inter_subset_left inter_subset_left subset_rfl
    inter_subset_right (fun s hs => hs.1) measurableSet_Icc h1 (fun o => ?_)
    (fun o s h' h => ?_) (fun s hs => ⟨⟨(hJ hs).1, habT hs.2⟩, hs.2⟩)
    (fun s hs => ⟨(hJ hs).2, hs.2⟩) (fun s hs => ⟨hJP hs, (habT hs.2).trans_lt hTtn⟩)
  · have hlt : T < τ (o.map g) := by
      cases o
      · exact hTtn
      · exact (hTt _).trans_eq (hτ _).symm
    ext s
    constructor
    · rintro ⟨⟨hs, -⟩, hB⟩
      exact ⟨⟨hs, habT hB.2⟩, hB⟩
    · rintro ⟨⟨hs, -⟩, hB⟩
      exact ⟨⟨hs, (mem_Iic.mp (habT hB.2)).trans_lt hlt⟩, hB⟩
  · cases o with
    | none => exact Subtype.ext (hμ s h' h.2)
    | some n =>
      exact Subtype.ext (congrArg (fun κ => κ (x (g n))) ((P (some (g n))).flow.kernel_comp
        ⟨s, h.1⟩ ⟨T, C.subset_domain _ (hT (some n))⟩ (ts (g n)) h.2 (hTt n).le)).symm

/-- **Journal Theorem 6.20** (compactness of sequences of points), with (6.30) on the compact
intervals of the interval domain, for a time function `τ` of the indices. Let metric flow pairs
over an interval limit domain converge within a correspondence on compact time-intervals,
uniformly over `J`, all flows being `H`-concentrated. Let points `x n` at times `ts n → τ none`
have primal transport distance at most `D` from the distinguished conjugate heat flows, where
`τ (some n) = ts n`, the limit time `τ none` lies in the limit domain `I none` (it need not be a
time of the limit pair), and the limit domain contains a time before `τ none`. Then along a
subsequence `κ` there is a conjugate heat flow `μ` on the open past of `τ none` in the limit
flow such that
* (6.29) its variance at every time `s` is at most `H (τ none - s)`;
* (6.30) the backward kernel flows of the points `x (κ k)` on the open pasts of their times
  converge to `μ` within the reindexed correspondence on every compact interval of
  `I none ∩ Iio (τ none)`, uniformly over `J`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_onCompactsIn_indexed
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times)
    {τ : Option ℕ → ℝ} (hτ : ∀ n, τ (some n) = ts n)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 (τ none))) (hτI : τ none ∈ I none)
    (hpast : ∃ s ∈ I none, s < τ none) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (τ none - s))) ∧
      ConjugateFlowConvergesWithinOnCompactsIn (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (τ (o.map κ))) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => (hs.2.trans_eq (hτ (κ k))).le) J
        (I none ∩ Iio (τ none)) := by
  classical
  obtain ⟨s₀, hs₀I, hs₀t⟩ := hpast
  -- Lemma 6.3: one subsequence converging time-wise outside a null set
  obtain ⟨κ₀, hκ₀, E, hEanti, hE, -, hEnull, -, hconvE, -⟩ := h.exists_subsequence_timewise hI
  -- times `T k ↗ τ none` of the limit flow outside that null set
  have hZ : volume ((I none \ (P none).times) ∪ ⋂ N, E N) = 0 :=
    measure_union_null (P none).null_compl hEnull
  have hTex (k : ℕ) : ∃ T ∈ Ioo (max s₀ (τ none - 1 / ((k : ℝ) + 1))) (τ none),
      T ∉ (I none \ (P none).times) ∪ ⋂ N, E N := by
    refine exists_mem_Ioo_notMem_of_null (max_lt hs₀t ?_) hZ
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose T hTIoo hTZ using hTex
  have hTI (k : ℕ) : T k ∈ I none :=
    hI.out hs₀I hτI ⟨(le_max_left _ _).trans (hTIoo k).1.le, (hTIoo k).2.le⟩
  have hTP (k : ℕ) : T k ∈ (P none).times := by
    by_contra hn
    exact hTZ k (Or.inl ⟨hTI k, hn⟩)
  have hTE (k : ℕ) : ∃ N, T k ∉ E N := by
    by_contra hn
    push Not at hn
    exact hTZ k (Or.inr (mem_iInter.mpr hn))
  choose M hM using hTE
  have hTL (k : ℕ) {N : ℕ} (hN : M k ≤ N) : T k ∈ I none \ E N :=
    ⟨hTI k, fun h' => hM k (hEanti hN h')⟩
  have hTlt (k : ℕ) : T k < τ none := (hTIoo k).2
  have hTlim : Tendsto T atTop (𝓝 (τ none)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun k => (le_max_right _ _).trans (hTIoo k).1.le) fun k => (hTlt k).le
    simpa using (tendsto_const_nhds (x := τ none)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hTw (k : ℕ) : Icc (T k) (T k) ⊆ I none := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr (hTI k)
  have hTC (k : ℕ) : T k ∈ C.times none := by
    obtain ⟨n, hn⟩ := ((hconvE (M k)) (T k) (T k) (hTw k)).2.1.exists
    exact (hn.2 ⟨hTL k le_rfl, left_mem_Icc.mpr le_rfl⟩).2
  -- Claim 6.20.1 at every `T k`, combined by the diagonal argument
  let Q : ℕ → (ℕ → ℕ) → Prop := fun k ψ =>
    ∃ ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T k, C.subset_domain none (hTC k)⟩),
      metricVariance ρ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal (H * (τ none - T k)) ∧
      KernelRowsTendsto C ts x (hTC k) (fun n => κ₀ (ψ n)) ρ
  obtain ⟨d, hd, hdQ⟩ := exists_strictMono_diagonal (P := Q)
    (fun k ψ hψ => by
      obtain ⟨ψ', hψ', ρ, hρv, hρ⟩ := exists_kernelRowsTendsto
        ((hconvE (M k)).comp_tendsto hψ.tendsto_atTop) (hκ₀.comp hψ).tendsto_atTop
        (fun n => hH (some n)) ts ht x hD (hTL k le_rfl) (hTC k) (hTlt k)
      exact ⟨ψ', hψ', ρ, hρv, hρ⟩)
    (fun k f _ hQ ψ hψ => by
      obtain ⟨ρ, hρv, hρ⟩ := hQ
      exact ⟨ρ, hρv, hρ.comp hψ.tendsto_atTop⟩)
  let κ : ℕ → ℕ := fun n => κ₀ (d n)
  have hκ : StrictMono κ := hκ₀.comp hd
  have hQ (k : ℕ) : ∃ ρ : ProbabilityMeasure
      ((P none).flow.Slice ⟨T k, C.subset_domain none (hTC k)⟩),
      metricVariance ρ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal (H * (τ none - T k)) ∧
      KernelRowsTendsto C ts x (hTC k) κ ρ := by
    obtain ⟨ρ, hρv, hρ⟩ := hdQ k
    exact ⟨ρ, hρv, fun ε hε => eventually_of_eventually_add k (hρ ε hε)⟩
  choose ρ hρv hρ using hQ
  -- Theorem 6.13 at every `T k` on the compact intervals of `I none ∩ Iic (T k)`, along a tail
  -- of the subsequence embedding `T k`
  have hB (k N₀ : ℕ) (hN₀ : M k ≤ N₀) : ∃ N : ℕ,
      ∃ hT : ∀ o, T k ∈ (C.reindex (Option.map fun n => κ (n + N))).times o,
      ∃ hTt : ∀ n, T k < (ts (κ (n + N)) : ℝ),
      ConjugateFlowConvergesWithinOnCompactsIn (C.reindex (Option.map fun n => κ (n + N)))
        (fun o => (P (o.map fun n => κ (n + N))).times ∩ Iic (T k))
        (fun _ => inter_subset_left)
        ((C.reindex (Option.map fun n => κ (n + N))).terminalFlow hT
          (terminalRows C ts x (fun n => κ (n + N)) hT (fun n => (hTt n).le) (ρ k)))
        ((I none \ E N₀) ∩ Iic (T k)) (I none ∩ Iic (T k)) := by
    have hev1 : ∀ᶠ n in atTop, T k ∈ C.times (some (κ n)) :=
      (((hconvE N₀).comp_tendsto hd.tendsto_atTop) (T k) (T k) (hTw k)).2.1.mono
        fun n hn => (hn.2 ⟨hTL k hN₀, left_mem_Icc.mpr le_rfl⟩).1
    have hev2 : ∀ᶠ n in atTop, T k < (ts (κ n) : ℝ) :=
      (ht.comp hκ.tendsto_atTop).eventually (lt_mem_nhds (hTlt k))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
    have hT : ∀ o, T k ∈ (C.reindex (Option.map fun n => κ (n + N))).times o := by
      rintro (_ | n)
      · exact hTC k
      · exact (hN (n + N) le_add_self).1
    have hTt : ∀ n, T k < (ts (κ (n + N)) : ℝ) := fun n => (hN (n + N) le_add_self).2
    exact ⟨N, hT, hTt, conjugateFlowConvergesWithinOnCompactsIn_terminalRows hI
      ((hconvE N₀).comp_tendsto (hd.tendsto_atTop.comp (tendsto_add_atTop_nat N))) ts x
      (hTL k hN₀) hT (fun n => (hTt n).le) (ρ k) ((hρ k).comp (tendsto_add_atTop_nat N))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hρv k))⟩
  -- compatibility of the limits at two times
  have hcons (j k : ℕ) (hjk : T j ≤ T k) : (ρ j).toMeasure =
      (P none).flow.kernel ⟨T j, hTP j⟩ ⟨T k, hTP k⟩ hjk ∘ₘ (ρ k).toMeasure := by
    obtain ⟨N, hT, hTt, hconv⟩ := hB k (max (M j) (M k)) (le_max_right _ _)
    exact toMeasure_eq_kernel_comp ts x hT (fun n => (hTt n).le) (ρ k)
      (hconv.onCompacts fun s hs => ⟨(P none).subset hs.1, hs.2⟩)
      (hTL j (le_max_left _ _)) hjk (hTC j) (ρ j) ((hρ j).comp (tendsto_add_atTop_nat N))
  have hwd (s : ℝ) (hs : s ∈ (P none).times) (j k : ℕ) (hj : s ≤ T j) (hk : s ≤ T k) :
      (P none).flow.kernel ⟨s, hs⟩ ⟨T j, hTP j⟩ hj ∘ₘ (ρ j).toMeasure =
        (P none).flow.kernel ⟨s, hs⟩ ⟨T k, hTP k⟩ hk ∘ₘ (ρ k).toMeasure := by
    rcases le_total (T j) (T k) with hjk | hkj
    · rw [hcons j k hjk, Measure.comp_assoc, (P none).flow.kernel_comp]
    · rw [hcons k j hkj, Measure.comp_assoc, (P none).flow.kernel_comp]
  -- the glued conjugate heat flow on the open past of `τ none`
  have hex (s : ((P none).times ∩ Iio (τ none) : Set ℝ)) : ∃ k, (s : ℝ) ≤ T k :=
    (hTlim.eventually (lt_mem_nhds s.2.2)).exists.imp fun _ h => h.le
  choose kk hkk using hex
  let μ : ((P none).flow.restrict (inter_subset_left :
      (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow :=
    { probability := fun s => ((P none).flow.kernel ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ (hkk s) ∘ₘ
        (ρ (kk s)).toMeasure).toProbabilityMeasure
      reproduction := fun s r hsr => by
        change (P none).flow.kernel ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ (hkk s) ∘ₘ
            (ρ (kk s)).toMeasure = (P none).flow.kernel ⟨s, s.2.1⟩ ⟨r, r.2.1⟩ hsr ∘ₘ
            ((P none).flow.kernel ⟨r, r.2.1⟩ ⟨T (kk r), hTP (kk r)⟩ (hkk r) ∘ₘ
              (ρ (kk r)).toMeasure)
        rw [Measure.comp_assoc, (P none).flow.kernel_comp]
        exact hwd s s.2.1 _ _ (hkk s) ((show (s : ℝ) ≤ r from hsr).trans (hkk r)) }
  -- (6.29), by journal Proposition 3.23 for the kernel mixtures
  have hvar (s : ((P none).times ∩ Iio (τ none) : Set ℝ)) :
      metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (τ none - s)) := by
    have hsk := hkk s
    calc metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure
        = metricVariance ((P none).flow.kernel ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ hsk ∘ₘ
            (ρ (kk s)).toMeasure) ((P none).flow.kernel ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ hsk ∘ₘ
            (ρ (kk s)).toMeasure) := rfl
      _ ≤ metricVariance (ρ (kk s)).toMeasure (ρ (kk s)).toMeasure +
          ENNReal.ofReal (H * (T (kk s) - s)) :=
        metricVariance_comp_kernel_le _ _ _ _ fun y z =>
          hH none ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ hsk y z
      _ ≤ ENNReal.ofReal (H * (τ none - T (kk s))) + ENNReal.ofReal (H * (T (kk s) - s)) :=
        add_le_add (hρv (kk s)) le_rfl
      _ = ENNReal.ofReal (H * (τ none - s)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg H.coe_nonneg (sub_nonneg.mpr (hTlt _).le))
          (mul_nonneg H.coe_nonneg (sub_nonneg.mpr hsk))]
        congr 1
        ring
  -- (6.30), window by window, the windows ranging over `I none ∩ Iio (τ none)`
  refine ⟨κ, hκ, μ, hvar, ?_⟩
  refine ConjugateFlowConvergesWithinOnCompactsIn.congr_flows
    (μ := fun o => kernelFlows ts x hτ μ (o.map κ)) ?_ fun o => by cases o <;> rfl
  intro a b hab
  have habI : Icc a b ⊆ I none := fun s hs => (hab hs).1
  obtain ⟨k, hk⟩ : ∃ k, Icc a b ⊆ Iic (T k) := by
    by_cases hab' : a ≤ b
    · obtain ⟨k, hk⟩ := (hTlim.eventually (lt_mem_nhds (hab ⟨hab', le_rfl⟩).2)).exists
      exact ⟨k, fun s hs => hs.2.trans hk.le⟩
    · exact ⟨0, fun s hs => absurd (hs.1.trans hs.2) hab'⟩
  obtain ⟨N, hT, hTt, hconv⟩ := hB k (M k) le_rfl
  obtain ⟨n, hn⟩ := (h a b habI).2.1.exists
  have hJ : J ∩ Icc a b ⊆ (I none \ E (M k)) ∩ A := fun s hs =>
    ⟨(hE (M k)).2 ⟨hs.1, habI hs.2⟩, C.subset_ambient none (hn.2 hs).2⟩
  exact ConjugateFlowConvergesWithin.of_reindex_add C inter_subset_left
    (S := fun o => (P o).times ∩ Iio (τ o)) (fun _ => inter_subset_left)
    (kernelFlows ts x hτ μ) N
    (conjugateFlowConvergesWithin_kernelFlows_of_onCompactsIn ts x hτ hT hTt (hTlt k) (ρ k)
      hconv μ (fun s hs hsT => hwd s hs.1 _ _ (hkk ⟨s, hs⟩) hsT) (fun s hs => ⟨habI hs, hk hs⟩)
      hk hJ fun s hs => C.subset_domain none (hn.2 hs).2)

/-- **Journal Theorem 6.20** (compactness of sequences of points), with (6.30) on the compact
intervals of the interval domain. Let metric flow pairs over an interval limit domain converge
within a correspondence on compact time-intervals, uniformly over `J`, all flows being
`H`-concentrated. Let points `x n` at times `ts n → tlim` have primal transport distance at most
`D` from the distinguished conjugate heat flows, where the limit time `tlim` lies in the limit
domain `I none` (it need not be a time of the limit pair), and let the limit domain contain a
time before `tlim`. Then along a subsequence `κ` there is a conjugate heat flow `μ` on the open
past of `tlim` in the limit flow such that
* (6.29) its variance at every time `s` is at most `H (tlim - s)`;
* (6.30) the backward kernel flows of the points `x (κ k)` on the open pasts of their times
  converge to `μ` within the reindexed correspondence on every compact interval of
  `I none ∩ Iio tlim`, uniformly over `J`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_onCompactsIn
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times) {tlim : ℝ}
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 tlim)) (htlim : tlim ∈ I none)
    (hpast : ∃ s ∈ I none, s < tlim) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio tlim ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (tlim - s))) ∧
      ConjugateFlowConvergesWithinOnCompactsIn (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio ((o.map κ).elim tlim fun n => (ts n : ℝ)))
        (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J (I none ∩ Iio tlim) :=
  h.exists_kernelFlowFrom_limit_onCompactsIn_indexed hI hH ts
    (τ := fun o => o.elim tlim fun n => (ts n : ℝ)) (fun _ => rfl) ht htlim hpast x hD

/-- **Journal Theorem 6.20** with (6.30) on the compact intervals of the interval domain, when
the limit time is an actual time `t none` of the limit pair: the special case of
`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_onCompactsIn` with `tlim = t none` and
`ts n = t (some n)`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_onCompactsIn_of_mem_times
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (t : ∀ o, (P o).times)
    (ht : Tendsto (fun n => (t (some n) : ℝ)) atTop (𝓝 (t none)))
    (hpast : ∃ s ∈ I none, s < t none) (x : ∀ n, (P (some n)).flow.Slice (t (some n)))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (t (some n))) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (t none : ℝ) ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (t none - s))) ∧
      ConjugateFlowConvergesWithinOnCompactsIn (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (t (o.map κ) : ℝ)) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (t (some (κ k))) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J (I none ∩ Iio (t none : ℝ)) :=
  h.exists_kernelFlowFrom_limit_onCompactsIn_indexed hI hH (fun n => t (some n))
    (τ := fun o => (t o : ℝ)) (fun _ => rfl) ht ((P none).subset (t none).2) hpast x hD

/-- **Journal Theorem 6.20**, with (6.29) stated literally as the limit of the variances of the
limit flow as `s ↗ tlim` within its domain, together with (6.30) on the compact intervals of
`I none ∩ Iio tlim`. The limit time `tlim` lies in the limit domain `I none`; it need not be a
time of the limit pair. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_tendsto_onCompactsIn
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times) {tlim : ℝ}
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 tlim)) (htlim : tlim ∈ I none)
    (hpast : ∃ s ∈ I none, s < tlim) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio tlim ⊆ (P none).times)).ConjugateHeatFlow,
      Tendsto (fun s => metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure)
        (comap ((↑) : ((P none).times ∩ Iio tlim : Set ℝ) → ℝ) (𝓝[<] tlim)) (𝓝 0) ∧
      ConjugateFlowConvergesWithinOnCompactsIn (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio ((o.map κ).elim tlim fun n => (ts n : ℝ)))
        (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J (I none ∩ Iio tlim) := by
  obtain ⟨κ, hκ, μ, hvar, hconv⟩ :=
    h.exists_kernelFlowFrom_limit_onCompactsIn hI hH ts ht htlim hpast x hD
  exact ⟨κ, hκ, μ, tendsto_zero_of_le_ofReal_mul_sub _ hvar, hconv⟩

/-- **Journal Theorem 6.20** with (6.29) as a limit and (6.30) on the compact intervals of the
interval domain, when the limit time is an actual time `t none` of the limit pair: the special
case of `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_tendsto_onCompactsIn` with
`tlim = t none`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_tendsto_onCompactsIn_of_mem_times
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (t : ∀ o, (P o).times)
    (ht : Tendsto (fun n => (t (some n) : ℝ)) atTop (𝓝 (t none)))
    (hpast : ∃ s ∈ I none, s < t none) (x : ∀ n, (P (some n)).flow.Slice (t (some n)))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (t (some n))) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (t none : ℝ) ⊆ (P none).times)).ConjugateHeatFlow,
      Tendsto (fun s => metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure)
        (comap ((↑) : ((P none).times ∩ Iio (t none : ℝ) : Set ℝ) → ℝ) (𝓝[<] (t none : ℝ)))
        (𝓝 0) ∧
      ConjugateFlowConvergesWithinOnCompactsIn (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (t (o.map κ) : ℝ)) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (t (some (κ k))) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J (I none ∩ Iio (t none : ℝ)) := by
  obtain ⟨κ, hκ, μ, hvar, hconv⟩ :=
    h.exists_kernelFlowFrom_limit_onCompactsIn_of_mem_times hI hH t ht hpast x hD
  exact ⟨κ, hκ, μ, tendsto_zero_of_le_ofReal_mul_sub _ hvar, hconv⟩
end Bamler.MetricFlowPair
