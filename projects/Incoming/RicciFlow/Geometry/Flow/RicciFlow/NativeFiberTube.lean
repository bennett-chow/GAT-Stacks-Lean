/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRapidIdeal

/-! # A uniform tube from local fiber estimates -/
noncomputable section
open scoped Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open Filter Set

/-- Local bounds at the fiber and continuity on the compact source
give one power and one distance constant for any prescribed neighborhood. -/
def nativeFiberTubeContract : Prop :=
  ∀ {R Y : Type*} [MetricSpace R] [CompactSpace R] [MetricSpace Y]
    (f : R → Y) (y : Y) (L : ℝ≥0) (N : Set R), Continuous f →
    (∀ a, f a = y → N ∈ 𝓝 a) →
    (∀ a, f a = y → ∃ U ∈ 𝓝 a, ∃ (k : ℕ) (H : ℝ), 0 < k ∧ 0 ≤ H ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ U, dist (f v) y ≤ L * r ^ k →
        ∃ b, f b = y ∧ dist v b ≤ H * r ^ 2) →
    ∃ (k : ℕ) (H : ℝ), 0 < k ∧ 0 ≤ H ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v, dist (f v) y ≤ L * r ^ k →
        v ∈ N ∧ ∃ b : {a | f a = y}, dist v b.val ≤ H * r ^ 2

/-- Combine neighborhoods by taking the greater exponent at each
union. Points outside the fiber contribute a vacuous estimate. -/
theorem native_fiber_tube : nativeFiberTubeContract := by
  intro R Y _ _ _ f y L N hf hN hloc
  let good := fun U : Set R => ∃ (k : ℕ) (H : ℝ), 0 < k ∧ 0 ≤ H ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ U, dist (f v) y ≤ L * r ^ k →
      v ∈ N ∧ ∃ b : {a | f a = y}, dist v b.val ≤ H * r ^ 2
  suffices good univ by
    obtain ⟨k, H, hk, hH, hall⟩ := this
    exact ⟨k, H, hk, hH, hall.mono fun _ h v => h v (mem_univ _)⟩
  refine IsCompact.induction_on isCompact_univ (p := good) ?_ ?_ ?_ ?_
  · exact ⟨1, 0, one_pos, le_rfl, Eventually.of_forall fun _ _ hv => False.elim hv⟩
  · rintro U V hsub ⟨k, H, hk, hH, hV⟩
    exact ⟨k, H, hk, hH, hV.mono fun _ h v hv => h v (hsub hv)⟩
  · rintro U V ⟨i, A, hi, hA, hU⟩ ⟨j, B, _, _, hV⟩
    refine ⟨max i j, max A B, hi.trans_le (le_max_left _ _), hA.trans (le_max_left _ _), ?_⟩
    filter_upwards [hU, hV, Ioo_mem_nhdsGT zero_lt_one] with r hu hv hr
    rintro v (hx | hx) ht
    · have he := pow_le_pow_of_le_one hr.1.le hr.2.le (le_max_left i j)
      obtain ⟨hn, b, hb⟩ := hu v hx (ht.trans (mul_le_mul_of_nonneg_left he L.coe_nonneg))
      exact ⟨hn, b, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
    · have he := pow_le_pow_of_le_one hr.1.le hr.2.le (le_max_right i j)
      obtain ⟨hn, b, hb⟩ := hv v hx (ht.trans (mul_le_mul_of_nonneg_left he L.coe_nonneg))
      exact ⟨hn, b, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  intro a _
  rw [nhdsWithin_univ]
  by_cases ha : f a = y
  · obtain ⟨U, hu, k, H, hk, hH, hl⟩ := hloc a ha
    refine ⟨U ∩ N, inter_mem hu (hN a ha), k, H, hk, hH, ?_⟩
    filter_upwards [hl] with r hr
    intro v hv ht
    obtain ⟨b, hby, hb⟩ := hr v hv.1 ht
    exact ⟨hv.2, ⟨b, hby⟩, hb⟩
  have hd := dist_pos.mpr ha
  refine ⟨{v | dist (f a) y / 2 < dist (f v) y}, ?_, 1, 0, one_pos, le_rfl, ?_⟩
  · exact (hf.dist continuous_const).continuousAt.eventually (lt_mem_nhds (half_lt_self hd))
  have ht : Tendsto (fun r : ℝ => (L : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.const_mul (L : ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hd))] with r hr
  intro v hv hle
  rw [pow_one] at hle
  exact False.elim ((lt_trans hr hv).not_ge hle)

end DifferentialGeometry.PDE.RicciFlow
end
