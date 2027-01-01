/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Longitudinal witnesses from a single increasing sum of deficits -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- The edge estimate at a fixed proper time after pointed Poincaré, the unit
gradient bound, and the Bochner inequality retaining both endpoint energies.
The error constant may depend on the index, pole and intermediate time. -/
def longitudinalHeatBounds (a : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (T p : ℝ)
    (E : ℕ → ℝ → ℝ) (J : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ∀ r ∈ Ioo (a i) T, E i r ≤ 1 ∧
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (w i (p + t) - w i p) ^ 2 ≤ t ^ 2 * (E i r + K * t)) ∧
  (∀ i b c, a i < b → b < c → c < T → 2 * J i b c ≤ E i b - E i c)

private lemma diagonal_clocks {T : ℝ} (P : ℕ → ℝ → Prop)
    (hp : ∀ i, ∀ᶠ s in 𝓝[<] T, P i s) :
    ∃ a : ℕ → ℝ, StrictMono a ∧ Tendsto a atTop (𝓝 T) ∧ ∀ i, P i (a i) := by
  obtain ⟨b, hb, _, ht⟩ := exists_seq_strictMono_tendsto_nhdsWithin T
  choose N hN using fun i => eventually_atTop.1 (ht.eventually (hp i))
  let k : ℕ → ℕ := Nat.rec (N 0) fun i n => max (n + 1) (N (i + 1))
  have hk : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  refine ⟨b ∘ k, hb.comp hk, (tendsto_nhds_of_tendsto_nhdsWithin ht).comp
    hk.tendsto_atTop, fun i => hN i (k i) ?_⟩
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_max_right _ _

private lemma separated_scales {a : ℕ → ℝ} {T : ℝ} (ha : StrictMono a)
    (hb : ∀ i, a i < T) (ht : Tendsto a atTop (𝓝 T)) :
    ∃ lam : ℕ → ℝ, Tendsto lam atTop (𝓝 0) ∧
      (∀ i, 0 < lam i ∧ lam i < (T - a i) / 4 ∧ lam (i + 1) < lam i / 4) := by
  let lam (i : ℕ) := ((1 : ℝ) / 8) ^ (i + 1) * (T - a i)
  have hp (i : ℕ) : 0 < lam i := mul_pos (by positivity) (sub_pos.mpr (hb i))
  have hu (i : ℕ) : lam i < (T - a i) / 4 := by
    have h : ((1 : ℝ) / 8) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold lam
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right h (sub_pos.mpr (hb i)).le, hb i]
  refine ⟨lam, ?_, fun i => ⟨hp i, hu i, ?_⟩⟩
  · have hlim := ((tendsto_const_nhds (x := T)).sub ht).div_const 4
    rw [sub_self, zero_div] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i => (hp i).le) (fun i => (hu i).le)
  have h := mul_lt_mul_of_pos_left (sub_lt_sub_left (ha (Nat.lt_succ_self i)) T)
    (show 0 < ((1 : ℝ) / 8) ^ (i + 1) by positivity)
  have hpos := hp i
  unfold lam at hpos ⊢
  rw [pow_succ _ (i + 1)]
  linarith only [h, hpos]

/-- Select the proper source tests and their scales before any interior point. -/
theorem longitudinal_source_sequence :
    ∀ {H : ℝ → Type*} {T l : ℝ} {F : ∀ s, H s → ℝ → ℝ},
    0 < T → 0 < l → (∀ s ∈ Ioo 0 T, Nonempty (H s)) →
    (∀ s ∈ Ioo 0 T, ∀ h, LipschitzOnWith 1 (F s h) (Icc 0 l)) →
    Tendsto (fun s => ⨆ h, F s h l - F s h 0) (𝓝[<] T) (𝓝 l) →
    ∃ (a : ℕ → ℝ) (h : ∀ i, H (a i)), StrictMono a ∧ Tendsto a atTop (𝓝 T) ∧
      (∀ i, a i ∈ Ioo 0 T ∧ l - ((1 : ℝ) / 4) ^ (i + 1) ≤ F (a i) (h i) l - F (a i) (h i) 0) ∧
      (∀ i, LipschitzOnWith 1 (F (a i) (h i)) (Icc 0 l)) ∧
      ∃ lam : ℕ → ℝ, Tendsto lam atTop (𝓝 0) ∧
      (∀ i, 0 < lam i ∧ lam i < (T - a i) / 4 ∧ lam (i + 1) < lam i / 4) := by
  intro H T l F hT _ hH hL ht
  have h (i : ℕ) : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo 0 T ∧
      ∃ h, l - ((1 : ℝ) / 4) ^ (i + 1) ≤ F s h l - F s h 0 := by
    have hlt : l - ((1 : ℝ) / 4) ^ (i + 1) < l := sub_lt_self _ (by positivity)
    filter_upwards [ht.eventually (eventually_gt_nhds hlt), self_mem_nhdsWithin,
      (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds] with s hs hu hp
    have : Nonempty (H s) := hH s ⟨hp, hu⟩
    obtain ⟨h, hh⟩ := exists_lt_of_lt_ciSup (f := fun h => F s h l - F s h 0) hs
    exact ⟨⟨hp, hu⟩, h, hh.le⟩
  obtain ⟨a, ha, hb, hgood⟩ := diagonal_clocks _ h
  choose h hh using fun i => (hgood i).2
  exact ⟨a, h, ha, hb, fun i => ⟨(hgood i).1, hh i⟩,
    fun i => hL _ (hgood i).1 _, separated_scales ha (fun i => (hgood i).1.2) hb⟩

private lemma sum_increments {u : ℕ → ℝ → ℝ} (hu : ∀ i, Monotone (u i))
    (hb : ∀ i t, u i t ∈ Icc 0 (((1 : ℝ) / 2) ^ (i + 1))) :
    ∃ H : ℝ → ℝ, Monotone H ∧
      ∀ x y : ℝ, x ≤ y → ∀ i, u i y - u i x ≤ H y - H x := by
  have hs (x : ℝ) : Summable (fun i => u i x) := by
    apply Summable.of_nonneg_of_le (fun i => (hb i x).1) (fun i => (hb i x).2)
    simp only [pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_right _
  refine ⟨fun x => ∑' i, u i x, fun x y h =>
    (hs x).tsum_le_tsum (fun i => hu i h) (hs y), ?_⟩
  intro x y h i
  rw [← (hs y).tsum_sub (hs x)]
  simpa only [Finset.sum_singleton] using
    ((hs y).sub (hs x)).sum_le_tsum {i} (fun j _ => sub_nonneg.mpr (hu j h))

private lemma secant_radius {H : ℝ → ℝ} {p l : ℝ} (hd : DifferentiableAt ℝ H p) (hp : p < l) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ p + ρ ≤ l ∧ ∀ t ∈ Icc 0 ρ, H (p + t) - H p ≤ C * t := by
  let C := 1 + |deriv H p|
  have hc : deriv H p < C := lt_add_of_pos_of_le one_pos (le_abs_self _)
  have hs := hd.hasDerivAt.tendsto_slope_zero_right.eventually (eventually_lt_nhds hc)
  obtain ⟨r, hr, hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  refine ⟨C, min r (l - p), le_add_of_nonneg_right (abs_nonneg _),
    lt_min hr (sub_pos.mpr hp), ?_, ?_⟩
  · linarith [min_le_right r (l - p)]
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · simp [← h]
  have hq : t⁻¹ * (H (p + t) - H p) < C :=
    hbound (show t ∈ Ioc 0 r from ⟨h, ht.2.trans (min_le_left _ _)⟩)
  exact ((inv_mul_lt_iff₀ h).mp hq).le.trans_eq (mul_comm _ _)

private lemma deficit_mono {w : ℝ → ℝ} {l : ℝ}
    (h : LipschitzOnWith 1 w (Icc 0 l)) :
    MonotoneOn (fun t => t - w t + w 0) (Icc 0 l) := by
  intro s hs t ht hst
  have hle := h.dist_le_mul t ht s hs
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr hst)] at hle
  linarith only [(le_abs_self _).trans hle]

/-- One derivative bounds the forward secants for all near-extremizers at once. -/
theorem simultaneous_longitudinal_secants :
    ∀ {w : ℕ → ℝ → ℝ} {l : ℝ}, 0 < l →
    (∀ i, LipschitzOnWith 1 (w i) (Icc 0 l)) →
    (∀ i, l - ((1 : ℝ) / 4) ^ (i + 1) ≤ w i l - w i 0) →
    ∀ᵐ p ∂volume.restrict (Ioo 0 l), ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ p + ρ ≤ l ∧
      ∀ i (t : ℝ), t ∈ Icc 0 ρ →
        t - (w i (p + t) - w i p) ∈ Icc 0 (C * ((1 : ℝ) / 2) ^ (i + 1) * t) := by
  intro w l hl hL he
  let f := fun i t => t - w i t + w i 0
  let g := fun t : ℝ => min l (max 0 t)
  have hg (t : ℝ) : g t ∈ Icc 0 l :=
    ⟨le_min hl.le (le_max_left _ _), min_le_left _ _⟩
  have hfix (t : ℝ) (ht : t ∈ Icc 0 l) : g t = t :=
    (congrArg (min l) (max_eq_right ht.1)).trans (min_eq_right ht.2)
  let u := fun (i : ℕ) t => (2 : ℝ) ^ (i + 1) * f i (g t)
  have hu (i : ℕ) : Monotone (u i) := by
    intro s t h
    exact mul_le_mul_of_nonneg_left (deficit_mono (hL i) (hg s) (hg t)
      (min_le_min le_rfl (max_le_max le_rfl h))) (by positivity)
  have hb (i : ℕ) (t : ℝ) : u i t ∈ Icc 0 (((1 : ℝ) / 2) ^ (i + 1)) := by
    have hm := deficit_mono (hL i)
    have h₀ : 0 ≤ f i (g t) := by
      simpa [f] using hm (left_mem_Icc.mpr hl.le) (hg t) (hg t).1
    have h₁ : f i (g t) ≤ ((1 : ℝ) / 4) ^ (i + 1) := by
      apply (hm (hg t) (right_mem_Icc.mpr hl.le) (hg t).2).trans
      linarith only [he i]
    refine ⟨mul_nonneg (by positivity) h₀, ?_⟩
    apply (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (i + 1))).trans_eq
    rw [← mul_pow]
    norm_num
  obtain ⟨H, hmono, hinc⟩ := sum_increments hu hb
  filter_upwards [ae_restrict_of_ae hmono.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioo] with p hd hp
  obtain ⟨C, ρ, hc, hr, hpr, ht⟩ := secant_radius hd hp.2
  refine ⟨C, ρ, hc, hr, hpr, ?_⟩
  intro i t hm
  have hp₀ := Ioo_subset_Icc_self hp
  have hp₁ : p + t ∈ Icc 0 l := ⟨add_nonneg hp₀.1 hm.1,
    (add_le_add_right hm.2 p).trans hpr⟩
  have hpt : p ≤ p + t := le_add_of_nonneg_right hm.1
  have hq := (hinc _ _ hpt i).trans (ht t hm)
  simp only [u, hfix p hp₀, hfix _ hp₁, f] at hq
  constructor
  · linarith only [deficit_mono (hL i) hp₀ hp₁ hpt]
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ (i + 1) by positivity)
  rw [← mul_assoc, mul_left_comm ((2 : ℝ) ^ (i + 1)) C, ← mul_pow]
  norm_num
  linarith only [hq]

private lemma slope_energy {ρ e K E : ℝ} {Δ : ℝ → ℝ}
    (hr : 0 < ρ) (hs : ∀ t ∈ Icc 0 ρ, t - Δ t ≤ e * t)
    (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, Δ t ^ 2 ≤ t ^ 2 * (E + K * t)) :
    (max 0 (1 - e)) ^ 2 ≤ E := by
  have he : Tendsto (fun t => E + K * t) (𝓝[>] 0) (𝓝 E) := by
    simpa only [id_eq, mul_zero, add_zero] using
      (tendsto_const_nhds (x := E)).add ((tendsto_const_nhds (x := K)).mul
        (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds))
  apply ge_of_tendsto he
  filter_upwards [hb, self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht hp hu
  have ht' : 0 < t := hp
  have hlow : t * max 0 (1 - e) ≤ |Δ t| := by
    rw [mul_max_of_nonneg _ _ ht'.le, mul_zero]
    exact max_le (abs_nonneg _) (by linarith only [hs t ⟨ht'.le, hu.le⟩, le_abs_self (Δ t)])
  have h := pow_le_pow_left₀ (mul_nonneg ht'.le (le_max_left _ _)) hlow 2
  rw [mul_pow, sq_abs] at h
  exact le_of_mul_le_mul_left (h.trans ht) (pow_pos ht' 2)

/-- Take the secant limit at a fixed clock before using the two energy endpoints. -/
theorem longitudinal_mass_action :
    ∀ {a : ℕ → ℝ} {w : ℕ → ℝ → ℝ} {p T C ρ : ℝ},
    0 < ρ → (∀ i (t : ℝ), t ∈ Icc 0 ρ →
        t - (w i (p + t) - w i p) ∈ Icc 0 (C * ((1 : ℝ) / 2) ^ (i + 1) * t)) →
    ∃ d : ℕ → ℝ, (∀ i, d i ∈ Icc (0 : ℝ) 1) ∧ Tendsto d atTop (𝓝 1) ∧
    ∀ {E : ℕ → ℝ → ℝ} {J : ℕ → ℝ → ℝ → ℝ},
      longitudinalHeatBounds a w T p E J → ∀ i, (∀ r ∈ Ioo (a i) T, (d i) ^ 2 ≤ E i r ∧ E i r ≤ 1) ∧
      ∀ b c, a i < b → b < c → c < T → 2 * J i b c ≤ 1 - (d i) ^ 2 := by
  intro a w p T C ρ hr hs
  let d := fun i : ℕ => max 0 (1 - C * ((1 : ℝ) / 2) ^ (i + 1))
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i
    have h := hs i ρ ⟨hr.le, le_rfl⟩
    have h₀ := nonneg_of_mul_nonneg_left (h.1.trans h.2) hr
    exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ h₀)⟩
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((ht.mul_const (1 / 2)).const_mul C))
    simpa only [d, pow_succ, zero_mul, mul_zero, sub_zero, max_eq_right zero_le_one] using h
  intro E J h i
  have hb (r : ℝ) (hm : r ∈ Ioo (a i) T) : d i ^ 2 ≤ E i r ∧ E i r ≤ 1 := by
    obtain ⟨hu, K, he⟩ := h.1 i r hm
    exact ⟨slope_energy (Δ := fun t => w i (p + t) - w i p) hr
      (fun t ht => (hs i t ht).2) he, hu⟩
  refine ⟨hb, ?_⟩
  intro b c h₁ h₂ h₃
  exact (h.2 i b c h₁ h₂ h₃).trans
    (sub_le_sub (hb b ⟨h₁, h₂.trans h₃⟩).2 (hb c ⟨h₁.trans h₂, h₃⟩).1)

/-- One tail for all permitted lags and offsets in a prescribed bounded interval. -/
theorem longitudinal_lag_alignment :
    ∀ {lam : ℕ → ℝ} {w : ℕ → ℝ → ℝ} {p l C ρ : ℝ},
    Tendsto lam atTop (𝓝 0) → (∀ i, 0 < lam i) → 1 ≤ C → 0 < ρ → p + ρ ≤ l →
    (∀ i (t : ℝ), t ∈ Icc 0 ρ →
        t - (w i (p + t) - w i p) ∈ Icc 0 (C * ((1 : ℝ) / 2) ^ (i + 1) * t)) →
    ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ q ∈ Icc (lam i / 32) (lam i / 16), ∀ z ∈ Icc 0 L,
      p + z * √q ≤ l ∧
      |(w i (p + z * √q) - w i p) / √q - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L := by
  intro lam w p l C ρ ht hp hc hr hl hs L hL
  have hlim : Tendsto (fun i => L * √(lam i / 16)) atTop (𝓝 0) := by
    simpa only [zero_div, Real.sqrt_zero, mul_zero] using ((ht.div_const 16).sqrt.const_mul L)
  filter_upwards [hlim.eventually (eventually_lt_nhds hr)] with i hi
  intro q hq z hz
  have hq' : 0 < q := (div_pos (hp i) (by norm_num : (0 : ℝ) < 32)).trans_le hq.1
  have hsq := Real.sqrt_pos.mpr hq'
  have hstep : z * √q ∈ Icc 0 ρ :=
    ⟨mul_nonneg hz.1 hsq.le,
      (mul_le_mul hz.2 (Real.sqrt_le_sqrt hq.2) hsq.le hL).trans hi.le⟩
  refine ⟨(add_le_add_right hstep.2 p).trans hl, ?_⟩
  have hb := hs i _ hstep
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hsq).mpr (sub_nonneg.mp hb.1)))]
  rw [neg_sub]
  apply le_of_mul_le_mul_right _ hsq
  rw [sub_mul, div_mul_cancel₀ _ hsq.ne']
  have hc' := zero_le_one.trans hc
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz.2 hsq.le)
    (show 0 ≤ C * ((1 : ℝ) / 2) ^ (i + 1) by positivity)
  linarith only [hb.2, hm]

end DifferentialGeometry.PDE.RicciFlow
end
