/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Order.RightOscillationFinite
/-! # Forward sampling by one prescribed sequence of times

Let `D` be a real function on a real time subset `I` with a one-sided modulus
`D s ≤ D t + ω (t - s)` for `s ≤ t`, where `ω` is continuous at `0` with `ω 0 = 0`. Fix ONE
sequence of times `T : ℕ → I`, chosen before any test set. If `K` is compact, `D` is continuous
on `K`, `T` is right-dense at every point of `K`, and `T` passes through every point of `K` at
which `D` is discontinuous in `I`, then for all large `N` and uniformly in `t ∈ K`, the least
of the first `N` sampled times at or after `t` is within `η` of `t` in time and `D` increases by at
most `η` from `t` to it. The modulus supplies the reverse inequality, giving two-sided closeness.

This differs from `IsCompact.exists_eventual_finite_forward_sampling`, whose samples are chosen
inside the compact set: here the sampler is fixed independently of `K`, so a single sampler
serves every compact continuity set at once.

The right density hypothesis `t ≤ T j < t + ε` at points of `K` already covers a maximum of `I`
that belongs to `K` (it must then be sampled); nothing is required when `sup I ∉ I`. The
discontinuity hypothesis cannot be dropped: a unit step at `1 / 2` with `K = {1 / 2}` and a
sampler that is right-dense at `1 / 2` but misses it violates the conclusion for every `N`.
-/
open Set Filter
open scoped Topology

/-- Among the first `N` terms of a sequence, some term at or after `t` is least among those. -/
private lemma exists_least_forward_index {α : Type*} [LinearOrder α] (T : ℕ → α) {N : ℕ}
    {t : α} (h : ∃ j < N, t ≤ T j) :
    ∃ k < N, t ≤ T k ∧ ∀ j < N, t ≤ T j → T k ≤ T j := by
  classical
  obtain ⟨j, hj, htj⟩ := h
  obtain ⟨k, hk, hmin⟩ := ((Finset.range N).filter fun i => t ≤ T i).exists_min_image T
    ⟨j, by simp [hj, htj]⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hk hmin
  exact ⟨k, hk.1, hk.2, fun i hi hti => hmin i ⟨hi, hti⟩⟩

/-- At a point of `K`, a sampled time at or just after it controls `D` from above on the
whole intervening interval: either the point itself is sampled, or `D` is continuous there. -/
private lemma exists_forward_witness {I : Set ℝ} {K : Set I} {D : I → ℝ} (T : ℕ → I)
    (hright : ∀ t ∈ K, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε)
    (hdisc : ∀ t ∈ K, ¬ ContinuousAt D t → t ∈ range T) {t₀ : I} (ht₀ : t₀ ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j, t₀ ≤ T j ∧ (T j : ℝ) - t₀ < ε ∧ ∀ s : I, t₀ ≤ s → s ≤ T j → D s < D t₀ + ε := by
  by_cases hmem : t₀ ∈ range T
  · obtain ⟨j, hj⟩ := hmem
    refine ⟨j, hj.ge, by simpa [hj] using hε, fun s hs hsj => ?_⟩
    rw [le_antisymm (hj ▸ hsj) hs]
    linarith
  · have hc : ContinuousAt D t₀ := by
      by_contra h
      exact hmem (hdisc t₀ ht₀ h)
    obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousAt_iff.mp hc ε hε
    obtain ⟨j, htj, hj⟩ := hright t₀ ht₀ (min ρ ε) (lt_min hρ hε)
    refine ⟨j, htj, by linarith [min_le_right ρ ε], fun s hs hsj => ?_⟩
    have hs' : (t₀ : ℝ) ≤ s := hs
    have hsj' : (s : ℝ) ≤ T j := hsj
    have hd := hcont (show dist s t₀ < ρ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs')]
      linarith [min_le_left ρ ε])
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]

/-- Near each point of `K`, one sampled index controls every point of `K` in a neighbourhood:
it lies at or after the point and every time between them has the required accuracy. -/
private lemma exists_nhds_forward_control {I : Set ℝ} {K : Set I} {D : I → ℝ}
    (hDK : ContinuousOn D K) {ω : ℝ → ℝ} (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + ω ((t : ℝ) - s)) (T : ℕ → I)
    (hright : ∀ t ∈ K, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε)
    (hdisc : ∀ t ∈ K, ¬ ContinuousAt D t → t ∈ range T) {η : ℝ} (hη : 0 < η)
    {t₀ : I} (ht₀ : t₀ ∈ K) :
    ∃ U ∈ 𝓝 t₀, ∃ N₀ : ℕ, ∀ t ∈ K ∩ U, ∃ j < N₀, t ≤ T j ∧
      ∀ s : I, t ≤ s → s ≤ T j → (s : ℝ) - t ≤ η ∧ D s - D t ≤ η := by
  have hcK : ContinuousWithinAt D K t₀ := hDK t₀ ht₀
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨ρ₁, hρ₁, hcont⟩ := Metric.continuousWithinAt_iff.mp hcK (η / 3) hη3
  obtain ⟨ρ₂, hρ₂, hsmall⟩ := Metric.continuousAt_iff.mp hω (η / 3) hη3
  obtain ⟨jL, hjL, hjLη, hjLD⟩ := exists_forward_witness T hright hdisc ht₀ hη3
  -- Points of `K` to the right of `t₀`.
  have hpart : ∃ R : ℝ, (t₀ : ℝ) < R ∧ ∃ jR, ∀ t ∈ K, t₀ < t → (t : ℝ) < R →
      t ≤ T jR ∧ ∀ s : I, t ≤ s → s ≤ T jR → (s : ℝ) - t ≤ η ∧ D s - D t ≤ η := by
    by_cases hacc : ∀ δ > 0, ∃ u ∈ K, t₀ < u ∧ (u : ℝ) < t₀ + δ
    · obtain ⟨δ₄, hδ₄, hup⟩ := hcK.exists_right_lt_add_of_order_modulus hω hω0 hmod hacc hη3
      set δ := min δ₄ (min ρ₁ η)
      have hδpos : 0 < δ := lt_min hδ₄ (lt_min hρ₁ hη)
      have hδ1 : δ ≤ δ₄ := min_le_left _ _
      have hδ2 : δ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
      have hδ3 : δ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨u, huK, htu, hu⟩ := hacc (δ / 2) (half_pos hδpos)
      obtain ⟨jR, hujR, hjR⟩ := hright u huK (δ / 2) (half_pos hδpos)
      have htu' : (t₀ : ℝ) < u := htu
      have hujR' : (u : ℝ) ≤ T jR := hujR
      refine ⟨T jR, by linarith, jR, fun t htK htt htR => ⟨htR.le, fun s hts hsj => ?_⟩⟩
      have htt' : (t₀ : ℝ) < t := htt
      have hts' : (t : ℝ) ≤ s := hts
      have hsj' : (s : ℝ) ≤ T jR := hsj
      have hjRδ : (T jR : ℝ) < t₀ + δ := by linarith
      have h1 := hup s (htt.trans_le hts) (by linarith)
      have h2 := hcont htK (show dist t t₀ < ρ₁ by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr htt')]
        linarith)
      rw [Real.dist_eq] at h2
      have h3 := (abs_lt.mp h2).1
      constructor
      · linarith
      · linarith
    · push Not at hacc
      obtain ⟨δ, hδ, hgap⟩ := hacc
      refine ⟨t₀ + δ, by linarith, 0, fun t htK htt htR => ?_⟩
      exact absurd (hgap t htK htt) (not_le.mpr htR)
  obtain ⟨R, hR, jR, hRpart⟩ := hpart
  set rL := min (min ρ₁ ρ₂) (η / 3)
  have hrLpos : 0 < rL := lt_min (lt_min hρ₁ hρ₂) hη3
  refine ⟨Subtype.val ⁻¹' Ioo ((t₀ : ℝ) - rL) R,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) hR),
    max jL jR + 1, ?_⟩
  rintro t ⟨htK, htL, htR⟩
  rcases le_or_gt t t₀ with htt | htt
  · refine ⟨jL, by omega, htt.trans hjL, fun s hts hsj => ?_⟩
    have htt' : (t : ℝ) ≤ t₀ := htt
    have hts' : (t : ℝ) ≤ s := hts
    have hsj' : (s : ℝ) ≤ T jL := hsj
    have hrL1 : rL ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hrL2 : rL ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hrL3 : rL ≤ η / 3 := min_le_right _ _
    have hdt := hcont htK (show dist t t₀ < ρ₁ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htt')]
      linarith)
    rw [Real.dist_eq] at hdt
    have hdt' := (abs_lt.mp hdt).1
    have hDs : D s < D t₀ + η / 3 := by
      rcases le_or_gt s t₀ with hst | hst
      · have hst' : (s : ℝ) ≤ t₀ := hst
        have h1 := hmod s t₀ hst
        have h2 := hsmall (show dist ((t₀ : ℝ) - s) 0 < ρ₂ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hst')]
          linarith)
        rw [Real.dist_eq, hω0, sub_zero] at h2
        linarith [(abs_lt.mp h2).2]
      · exact hjLD s hst.le hsj
    constructor
    · linarith
    · linarith
  · obtain ⟨htj, hbound⟩ := hRpart t htK htt htR
    exact ⟨jR, by omega, htj, hbound⟩

/-- **Prescribed forward sampling.** Let `D` satisfy a one-sided modulus `ω` (continuous at `0`,
`ω 0 = 0`) on a real time subset `I`, and let `K ⊆ I` be compact with `D` continuous on `K`.
Let one sequence of times `T` be right-dense at every point of `K` and pass through every point
of `K` where `D` is discontinuous. Then for all large `N`, uniformly in `t ∈ K`, the least of
`T 0, …, T (N - 1)` at or after `t` exists, is within `η` of `t`, and increases `D` by at most `η`.
No boundedness of `I` or `D` is assumed. -/
theorem IsCompact.eventually_prescribed_forward_sampling
    {I : Set ℝ} {K : Set I} (hK : IsCompact K) {D : I → ℝ} (hDK : ContinuousOn D K)
    {ω : ℝ → ℝ} (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + ω ((t : ℝ) - s))
    (T : ℕ → I)
    (hright : ∀ t ∈ K, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε)
    (hdisc : ∀ t ∈ K, ¬ ContinuousAt D t → t ∈ range T)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ t ∈ K, ∃ k < N, t ≤ T k ∧ (∀ j < N, t ≤ T j → T k ≤ T j) ∧
      (T k : ℝ) - t ≤ η ∧ D (T k) - D t ≤ η := by
  refine hK.induction_on (p := fun S => ∀ᶠ N in atTop, ∀ t ∈ S, ∃ k < N, t ≤ T k ∧
    (∀ j < N, t ≤ T j → T k ≤ T j) ∧ (T k : ℝ) - t ≤ η ∧ D (T k) - D t ≤ η) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun N t ht => absurd ht (notMem_empty t)
  · intro S S' hSS' h
    filter_upwards [h] with N hN t ht using hN t (hSS' ht)
  · intro S S' hS hS'
    filter_upwards [hS, hS'] with N h1 h2 t ht
    rcases ht with ht | ht
    exacts [h1 t ht, h2 t ht]
  · intro t₀ ht₀
    obtain ⟨U, hU, N₀, hN₀⟩ :=
      exists_nhds_forward_control hDK hω hω0 hmod T hright hdisc hη ht₀
    refine ⟨K ∩ U, inter_mem_nhdsWithin K hU, ?_⟩
    filter_upwards [eventually_ge_atTop N₀] with N hN t ht
    obtain ⟨j, hj, htj, hbound⟩ := hN₀ t ht
    obtain ⟨k, hk, htk, hmin⟩ := exists_least_forward_index T ⟨j, hj.trans_le hN, htj⟩
    exact ⟨k, hk, htk, hmin, hbound (T k) htk (hmin j (hj.trans_le hN) htj)⟩

/-- Two-sided form of prescribed forward sampling: under the same hypotheses, the least sampled
time at or after `t` also satisfies `|D (T k) - D t| ≤ η`. The lower bound comes from the
modulus. -/
theorem IsCompact.eventually_prescribed_forward_sampling_abs
    {I : Set ℝ} {K : Set I} (hK : IsCompact K) {D : I → ℝ} (hDK : ContinuousOn D K)
    {ω : ℝ → ℝ} (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + ω ((t : ℝ) - s))
    (T : ℕ → I)
    (hright : ∀ t ∈ K, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε)
    (hdisc : ∀ t ∈ K, ¬ ContinuousAt D t → t ∈ range T)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ t ∈ K, ∃ k < N, t ≤ T k ∧ (∀ j < N, t ≤ T j → T k ≤ T j) ∧
      (T k : ℝ) - t ≤ η ∧ |D (T k) - D t| ≤ η := by
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.continuousAt_iff.mp hω η hη
  filter_upwards [hK.eventually_prescribed_forward_sampling hDK hω hω0 hmod T hright hdisc
    (lt_min hη (half_pos hρ))] with N hN t ht
  obtain ⟨k, hk, htk, hmin, htime, hD⟩ := hN t ht
  have htk' : (t : ℝ) ≤ T k := htk
  refine ⟨k, hk, htk, hmin, htime.trans (min_le_left _ _),
    abs_le.mpr ⟨?_, hD.trans (min_le_left _ _)⟩⟩
  have h1 := hmod t (T k) htk
  have h2 := hsmall (show dist ((T k : ℝ) - t) 0 < ρ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr htk')]
    linarith [min_le_right η (ρ / 2)])
  rw [Real.dist_eq, hω0, sub_zero] at h2
  linarith [(abs_lt.mp h2).2]

/-- On an interval, a dense set of times containing the maximum (when it exists) is right-dense
at every point. This discharges the right-density hypothesis of prescribed forward sampling for
every compact set at once. -/
theorem Dense.exists_ge_lt_add_of_isTop {I : Set ℝ} [OrdConnected I] {S : Set I}
    (hS : Dense S) (htop : ∀ t : I, IsTop t → t ∈ S) (t : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ S, t ≤ s ∧ (s : ℝ) < t + ε := by
  by_cases ht : IsTop t
  · exact ⟨t, htop t ht, le_rfl, by linarith⟩
  obtain ⟨b, hb⟩ : ∃ b : I, t < b := by simpa [IsTop] using ht
  have hb' : (t : ℝ) < b := hb
  have hcI : min (b : ℝ) (t + ε) ∈ I :=
    Set.OrdConnected.out ‹OrdConnected I› t.2 b.2
      ⟨le_min hb'.le (by linarith), min_le_left _ _⟩
  obtain ⟨s, hsS, hts, hsc⟩ := hS.exists_between
    (show t < ⟨min (b : ℝ) (t + ε), hcI⟩ from lt_min hb' (by linarith))
  have hsc' : (s : ℝ) < min (b : ℝ) (t + ε) := hsc
  exact ⟨s, hsS, hts.le, hsc'.trans_le (min_le_right _ _)⟩
