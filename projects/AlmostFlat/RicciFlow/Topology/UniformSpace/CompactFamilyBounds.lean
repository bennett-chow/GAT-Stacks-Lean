/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith

/-! Common open neighborhoods and bounds for continuous families near a compact slice. -/
open Set

namespace ContinuousOn

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- A compact parameter slice mapped to an open target has a common open product neighborhood. -/
theorem exists_open_prod_mapsTo {H : P → X → Y} {D : Set (P × X)}
    (hH : ContinuousOn (fun q => H q.1 q.2) D) (hD : IsOpen D)
    {p : P} {K : Set X} (hK : IsCompact K) (hKD : ∀ x ∈ K, (p, x) ∈ D)
    {O : Set Y} (hO : IsOpen O) (hHO : ∀ x ∈ K, H p x ∈ O) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ K ⊆ V ∧
      ∀ q ∈ U, ∀ x ∈ V, (q, x) ∈ D ∧ H q x ∈ O := by
  obtain ⟨U, V, hU, hV, hp, hKV, hUV⟩ := generalized_tube_lemma
    (s := {p}) isCompact_singleton hK (hH.isOpen_inter_preimage hD hO) (by
      rintro ⟨q, x⟩ ⟨hq, hx⟩
      have hqp : q = p := hq
      subst q
      exact ⟨hKD x hx, hHO x hx⟩)
  exact ⟨U, V, hU, hV, hp (mem_singleton p), hKV,
    fun q hq x hx => hUV ⟨hq, hx⟩⟩

/-- Compact trajectories in an open target admit common parameter, initial, and time margins. -/
theorem exists_open_prod_time_interval {H : P → X → ℝ → Y}
    {D : Set (P × (X × ℝ))}
    (hH : ContinuousOn (fun q => H q.1 q.2.1 q.2.2) D) (hD : IsOpen D)
    {p : P} {K : Set X} (hK : IsCompact K) {b : ℝ} (hb : 0 ≤ b)
    (hKD : ∀ x ∈ K, ∀ t ∈ Icc 0 b, (p, (x, t)) ∈ D)
    {O : Set Y} (hO : IsOpen O) (hHO : ∀ x ∈ K, ∀ t ∈ Icc 0 b, H p x t ∈ O) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ K ⊆ V ∧ ∃ ε > 0,
      ∀ q ∈ U, ∀ x ∈ V, ∀ t ∈ Ioo (-ε) (b + ε),
        (q, (x, t)) ∈ D ∧ H q x t ∈ O := by
  obtain ⟨U, B, hU, hB, hp, hKB, hUB⟩ := exists_open_prod_mapsTo
    (H := fun q z => H q z.1 z.2) hH hD (hK.prod isCompact_Icc)
    (fun z hz => hKD z.1 hz.1 z.2 hz.2) hO (fun z hz => hHO z.1 hz.1 z.2 hz.2)
  obtain ⟨V, J, hV, hJ, hKV, hIJ, hVJ⟩ :=
    generalized_tube_lemma hK isCompact_Icc hB hKB
  obtain ⟨ε₀, hε₀, h₀⟩ := Metric.isOpen_iff.mp hJ 0 (hIJ ⟨le_rfl, hb⟩)
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.mp hJ b (hIJ ⟨hb, le_rfl⟩)
  refine ⟨U, V, hU, hV, hp, hKV, min ε₀ ε₁, lt_min hε₀ hε₁, ?_⟩
  intro q hq x hx t ht
  apply hUB q hq (x, t) (hVJ ⟨hx, ?_⟩)
  by_cases hleft : t < 0
  · apply h₀
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hleft]
    linarith [min_le_left ε₀ ε₁, ht.1]
  · by_cases hright : b < t
    · apply h₁
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hright)]
      linarith [min_le_right ε₀ ε₁, ht.2]
    · exact hIJ ⟨le_of_not_gt hleft, le_of_not_gt hright⟩

end ContinuousOn

namespace ContinuousOn

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [SeminormedAddCommGroup Y]

/-- One positive norm bound holds on a common open neighborhood of an actual compact slice. -/
theorem exists_norm_lt_on_open_prod {H : P → X → Y} {D : Set (P × X)}
    (hH : ContinuousOn (fun q => H q.1 q.2) D) (hD : IsOpen D)
    {p : P} {K : Set X} (hK : IsCompact K) (hKD : ∀ x ∈ K, (p, x) ∈ D) :
    ∃ M > 0, ∃ U V, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ K ⊆ V ∧
      ∀ q ∈ U, ∀ x ∈ V, (q, x) ∈ D ∧ ‖H q x‖ < M := by
  have hc : ContinuousOn (H p) K :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn (by
      intro x hx
      exact hKD x hx)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc.norm
  let M : ℝ := max B 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right B 0]
  obtain ⟨U, V, hU, hV, hp, hKV, hUV⟩ := ContinuousOn.exists_open_prod_mapsTo
    (H := fun p x => ‖H p x‖) (O := Iio M) hH.norm hD hK hKD isOpen_Iio (by
      intro x hx
      have hb : ‖H p x‖ ≤ B := hB (mem_image_of_mem (fun x => ‖H p x‖) hx)
      change ‖H p x‖ < M
      dsimp [M]
      linarith [le_max_left B 0])
  exact ⟨M, hM, U, V, hU, hV, hp, hKV, hUV⟩

/-- A fixed compact spatial support makes the nearby bound uniform on the whole state space. -/
theorem exists_norm_lt_of_support_subset {T : Type*} [TopologicalSpace T]
    {H : P → T → X → Y} {D : Set (P × (T × X))}
    (hH : ContinuousOn (fun q => H q.1 q.2.1 q.2.2) D) (hD : IsOpen D)
    {p : P} {I : Set T} {K : Set X} (hI : IsCompact I) (hK : IsCompact K)
    (hIKD : ∀ t ∈ I, ∀ x ∈ K, (p, (t, x)) ∈ D)
    (hzero : ∀ q t, t ∈ I → ∀ x, x ∉ K → H q t x = 0) :
    ∃ M > 0, ∃ U, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ t ∈ I, ∀ x, ‖H q t x‖ < M := by
  obtain ⟨M, hM, U, V, hU, _, hp, hKV, hUV⟩ := exists_norm_lt_on_open_prod
    (H := fun q z => H q z.1 z.2) hH hD (hI.prod hK)
    (fun z hz => hIKD z.1 hz.1 z.2 hz.2)
  refine ⟨M, hM, U, hU, hp, ?_⟩
  intro q hq t ht x
  by_cases hx : x ∈ K
  · exact (hUV q hq (t, x) (hKV ⟨ht, hx⟩)).2
  · simpa only [hzero q t ht x hx, norm_zero] using hM

end ContinuousOn
