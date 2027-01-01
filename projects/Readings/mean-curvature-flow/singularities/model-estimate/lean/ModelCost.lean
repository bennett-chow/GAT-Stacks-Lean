/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Models for the inverse-square estimate in mean curvature flow

We prove compactness, integral, and scale comparisons used in the book.
The geometric compactness and regularity theorems are inputs there.
-/

open Filter MeasureTheory
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER modelCost_escape
theorem modelCost_escape (L T : ℕ → ℝ) (growth : Tendsto L atTop atTop)
    (small : ∀ᶠ i in atTop, L i ^ 2 < T i) : Tendsto T atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [growth.eventually (eventually_ge_atTop (max b 1)), small] with i h hi
  obtain ⟨hb, hone⟩ := max_le_iff.mp h
  nlinarith
-- END READER modelCost_escape

-- BEGIN READER modelCost_exclusion
theorem modelCost_exclusion {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (compact : IsCompact K) (Z : ℕ → Set X)
    (avoid : ∀ p ∈ K, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : ℕ → X,
      (∀ n, x n ∈ Z (φ n)) → ¬Tendsto x atTop (𝓝 p)) :
    ∀ᶠ i in atTop, Disjoint K (Z i) := by
  by_contra h
  obtain ⟨φ, hφ, hit⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  choose y hy hz using fun n => Set.not_disjoint_iff.mp (hit n)
  obtain ⟨p, hp, ψ, hψ, lim⟩ := compact.tendsto_subseq hy
  exact avoid p hp (φ ∘ ψ) (hφ.comp hψ) (y ∘ ψ) (fun n => hz (ψ n)) lim
-- END READER modelCost_exclusion

-- BEGIN READER modelCost_removeDrift
theorem modelCost_removeDrift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (H E d : X → ℝ) (hH : Integrable (fun x => H x ^ 2) μ)
    (hE : Integrable (fun x => E x ^ 2) μ) (hd : Integrable (fun x => d x ^ 2) μ)
    (tri : ∀ᵐ x ∂μ, |H x| ≤ |E x| + |d x|) :
    (∫ x, H x ^ 2 ∂μ) ≤ 2 * (∫ x, E x ^ 2 ∂μ) + 2 * (∫ x, d x ^ 2 ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hE.const_mul 2) (hd.const_mul 2)]
  apply integral_mono_ae hH ((hE.const_mul 2).add (hd.const_mul 2))
  filter_upwards [tri] with x hx
  have h := pow_le_pow_left₀ (abs_nonneg (H x)) hx 2
  change H x ^ 2 ≤ 2 * E x ^ 2 + 2 * d x ^ 2
  nlinarith [sq_abs (H x), sq_abs (E x), sq_abs (d x), sq_nonneg (|E x| - |d x|)]
-- END READER modelCost_removeDrift

-- BEGIN READER modelCost_quiet
theorem modelCost_quiet (G : ℕ → ℝ → ℝ) (lo hi e : ℕ → ℝ)
    (a b u v : ℝ) (ab : a ≤ b)
    (mono : ∀ᶠ i in atTop, MonotoneOn (G i) (Set.Icc (lo i) (hi i)))
    (inside : ∀ᶠ i in atTop, lo i ≤ a ∧ b ≤ hi i)
    (gap : ∀ᶠ i in atTop, G i (hi i) - G i (lo i) ≤ e i)
    (small : Tendsto e atTop (𝓝 0))
    (left : Tendsto (fun i => G i a) atTop (𝓝 u))
    (right : Tendsto (fun i => G i b) atTop (𝓝 v)) : u = v := by
  have h : ∀ᶠ i in atTop, G i a ≤ G i b ∧ G i b - G i a ≤ e i := by
    filter_upwards [mono, inside, gap] with i hm hi' hg
    obtain ⟨ha, hb⟩ := hi'
    have hx : a ∈ Set.Icc (lo i) (hi i) := ⟨ha, ab.trans hb⟩
    have hy : b ∈ Set.Icc (lo i) (hi i) := ⟨ha.trans ab, hb⟩
    exact ⟨hm hx hy ab, le_trans (sub_le_sub (hm hy ⟨ha.trans (ab.trans hb), le_rfl⟩ hb)
      (hm ⟨le_rfl, ha.trans (ab.trans hb)⟩ hx ha)) hg⟩
  have h₁ := le_of_tendsto_of_tendsto left right (h.mono fun _ h' => h'.1)
  have h₂ := le_of_tendsto_of_tendsto (right.sub left) small (h.mono fun _ h' => h'.2)
  exact le_antisymm h₁ (sub_nonpos.mp h₂)
-- END READER modelCost_quiet

-- BEGIN READER modelCost_twoCenters
theorem modelCost_twoCenters (a b t H X Y : ℝ) (ab : a < b)
    (first : 2 * (a - t) * H + X = 0) (second : 2 * (b - t) * H + Y = 0) :
    ((b - t) * X - (a - t) * Y) / (b - a) = 0 := by
  rw [div_eq_iff (sub_pos.mpr ab).ne']
  linear_combination (b - t) * first - (a - t) * second
-- END READER modelCost_twoCenters

-- BEGIN READER modelCost_radial
theorem modelCost_radial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (closed : IsClosed S) (p x : V) (q : ℝ)
    (hq : 0 ≤ q) (contract : q < 1)
    (ray : ∀ n : ℕ, p + q ^ n • (x - p) ∈ S) : p ∈ S := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq contract).smul
    (tendsto_const_nhds (x := x - p))
  exact closed.mem_of_tendsto (by simpa using h.const_add p) (Eventually.of_forall ray)
-- END READER modelCost_radial

-- BEGIN READER modelCost_lastTime
theorem modelCost_lastTime (S : Set ℝ) (hne : S.Nonempty) (bd : BddAbove S)
    (P : ℝ → Prop) (pair : ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ t < b, P t) :
    S.Subsingleton ∨ (∀ b ∈ S, b ≤ sSup S) ∧ ∀ t < sSup S, P t := by
  by_cases hs : S.Subsingleton
  · exact Or.inl hs
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hs
  refine Or.inr ⟨fun _ h => le_csSup bd h, ?_⟩
  intro t ht
  obtain ⟨c, hc, ht'⟩ := exists_lt_of_lt_csSup hne ht
  rcases lt_or_gt_of_ne hab with h | h
  · rcases lt_or_ge a c with h' | h'
    · exact pair a ha c hc h' t ht'
    · exact pair a ha b hb h t ((ht'.trans_le h').trans h)
  · rcases lt_or_ge b c with h' | h'
    · exact pair b hb c hc h' t ht'
    · exact pair b hb a ha h t ((ht'.trans_le h').trans h)
-- END READER modelCost_lastTime

-- BEGIN READER modelCost_drop
theorem modelCost_drop (s : ℝ) (before after : ℕ) (drop : after < before)
    (past : -1 < s → before = 1) (future : s < 1 → after = 1)
    (unit : before = 1 → after ≠ 0) : s ≤ -1 ∧ 2 ≤ before ∧ after = 1 := by
  have time : s ≤ -1 := by
    by_contra! h
    have pos := unit (past h)
    have h' := past h
    omega
  have h := future (by linarith)
  exact ⟨time, by omega, h⟩
-- END READER modelCost_drop

-- BEGIN READER modelCost_separation
theorem modelCost_separation (r s : ℕ → ℝ) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε)
    (hr : Tendsto r atTop (𝓝 d))
    (upper : ∀ a > d, ∀ᶠ i in atTop, s i ≤ a) :
    ∀ᶠ i in atTop, s i < (1 + ε) * r i := by
  obtain ⟨a, ha, hb⟩ := exists_between (show d < (1 + ε) * d by nlinarith)
  filter_upwards [upper a ha, (hr.const_mul (1 + ε)).eventually (lt_mem_nhds hb)]
    with i hs hi
  exact hs.trans_lt hi
-- END READER modelCost_separation

-- BEGIN READER modelCost_ratio
theorem modelCost_ratio (a b d u e : ℝ) (small : u < d) (err : 2 * u ≤ e * (d - u))
    (ha : |a - d| ≤ u) (hb : |b - d| ≤ u) : |a / b - 1| ≤ e := by
  have A := abs_le.mp ha
  have B := abs_le.mp hb
  have pos : 0 < b := by linarith
  have he : 0 ≤ e := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos h (sub_pos.mpr small), abs_nonneg (a - d)]
  rw [div_sub_one pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
  have h := mul_le_mul_of_nonneg_left (show d - u ≤ b by linarith) he
  rw [abs_le]
  constructor <;> linarith
-- END READER modelCost_ratio

-- BEGIN READER modelCost_window
theorem modelCost_window (l τ r s : ℝ) (ht : 0 < τ) (small : 4 * (l * r) ^ 2 ≤ τ)
    (near : |s - τ| ≤ (l * r) ^ 2) :
    τ / 2 ≤ s ∧ s ≤ 2 * τ ∧ s + (l * r) ^ 2 < 2 * τ := by
  obtain ⟨a, b⟩ := abs_le.mp near
  exact ⟨by linarith, by linarith, by linarith⟩
-- END READER modelCost_window

-- BEGIN READER modelCost_lag
theorem modelCost_lag (l r R : ℝ) (hl : 0 < l) (hr : 0 ≤ r) (far : l ^ 2 * r ≤ R) :
    (l * r) ^ 2 ≤ (R / l) ^ 2 := by
  apply pow_le_pow_left₀ (mul_nonneg hl.le hr)
  rw [le_div_iff₀ hl]
  linarith
-- END READER modelCost_lag

-- BEGIN READER modelCost_budget
theorem modelCost_budget (G : ℝ → ℝ) (a b : ℕ → ℝ) (n : ℕ) (p B : ℝ)
    (mono : Monotone G) (lo : 0 ≤ G (a 0)) (hi : G (a n) ≤ B)
    (gap : ∀ i < n, p ≤ G (b i) - G (a i))
    (next : ∀ i < n, b i ≤ a (i + 1)) : n * p ≤ B := by
  have h : (∑ _i ∈ Finset.range n, p) ≤
      ∑ i ∈ Finset.range n, (G (a (i + 1)) - G (a i)) := by
    refine Finset.sum_le_sum fun i hi' => ?_
    have lt := Finset.mem_range.mp hi'
    exact (gap i lt).trans (sub_le_sub (mono (next i lt)) le_rfl)
  rw [Finset.sum_range_sub (fun i => G (a i))] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith
-- END READER modelCost_budget

-- BEGIN READER modelCost_ball
theorem modelCost_ball (r τ v C : ℝ) (hr : 0 < r) (ht : 0 < τ) (vol : v ≤ C * r ^ 4) :
    8 * v / (τ * r ^ 2) ≤ 8 * C * (r ^ 2 / τ) := by
  field_simp
  linarith
-- END READER modelCost_ball

-- BEGIN READER modelCost_sum
theorem modelCost_sum {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (cost : ι → ℝ) (F : ι → X → ℝ) (E : X → ℝ) (L N : ℝ)
    (hL : 0 ≤ L) (hf : ∀ i ∈ s, Integrable (F i) μ) (he : Integrable E μ)
    (each : ∀ i ∈ s, cost i ≤ L * ∫ x, F i x ∂μ)
    (overlap : ∀ᵐ x ∂μ, ∑ i ∈ s, F i x ≤ N * E x) :
    ∑ i ∈ s, cost i ≤ L * (N * ∫ x, E x ∂μ) := by
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum s hf]
  apply mul_le_mul_of_nonneg_left _ hL
  rw [← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum s hf) (he.const_mul N) overlap
-- END READER modelCost_sum

-- BEGIN READER modelCost_collar
theorem modelCost_collar {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r f : X → ℝ) (hf : Integrable f μ) (pos : ∀ᵐ x ∂μ, 0 < r x)
    (meas : Measurable r) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, if r x < u n then f x else 0 ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n x => if r x < u n then f x else (0 : ℝ)) (f := fun _ => (0 : ℝ))
    (fun x => ‖f x‖)
    (fun n => by
      have eq : (fun x => if r x < u n then f x else 0) = {x | r x < u n}.indicator f := by
        funext x
        by_cases h : r x < u n <;> simp [Set.indicator, h]
      rw [eq]
      exact hf.aestronglyMeasurable.indicator
        (measurableSet_lt meas (measurable_const (a := u n)))) hf.norm
    (fun n => ae_of_all _ fun x => by split <;> simp)
    (pos.mono fun x hx => tendsto_const_nhds.congr'
      ((hu.eventually (gt_mem_nhds hx)).mono fun n hn => (ite_eq_right (not_lt.mpr hn.le)).symm))
  simpa using h
-- END READER modelCost_collar

/-- One open neighborhood works for all the data in a compact relation. -/
-- BEGIN READER modelCost_family
theorem modelCost_family {Q X : Type*} [TopologicalSpace Q] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    {K : Set (Q × X)} (compact : IsCompact K)
    (r : X → ℝ) (drop : Q → ℝ) (f : X → ℝ) (g : Q → X → ℝ)
    (hr : Continuous r) (hd : Continuous drop) (rn : ∀ x, 0 ≤ r x)
    (dn : ∀ q, 0 ≤ drop q) (zero : ∀ q x, (q, x) ∈ K → drop q = 0 → 0 < r x)
    (pos : ∀ᵐ x ∂μ, 0 < r x) (hf : Integrable f μ) (hg : ∀ q, Integrable (g q) μ)
    (bound : ∀ q x, g q x ≤ f x) (support : ∀ q x, (q, x) ∉ K → g q x = 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) (up : ∀ n, 0 < u n) :
    ∃ U : Set X, IsOpen U ∧ {x | r x = 0} ⊆ U ∧ ∀ q, (∫ x in U, g q x ∂μ) ≤ drop q := by
  obtain ⟨b, hb, low⟩ : ∃ b : ℝ, 0 < b ∧ ∀ p ∈ K, b ≤ r p.2 + drop p.1 := by
    rcases K.eq_empty_or_nonempty with empty | ne
    · exact ⟨1, zero_lt_one, by simp [empty]⟩
    obtain ⟨p, hp, hmin⟩ := compact.exists_isMinOn ne
      ((hr.comp continuous_snd).add (hd.comp continuous_fst)).continuousOn
    refine ⟨r p.2 + drop p.1, ?_, fun y hy => hmin hy⟩
    rcases (dn p.1).eq_or_lt with h | h
    · exact add_pos_of_pos_of_nonneg (zero _ _ hp h.symm) (dn _)
    · exact add_pos_of_nonneg_of_pos (rn _) h
  have t := hu.add (modelCost_collar μ r f hf pos hr.measurable u hu)
  rw [add_zero] at t
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds hb)).exists
  let U := {x | r x < u n}
  have op : IsOpen U := isOpen_lt hr continuous_const
  refine ⟨U, op, fun x hx => lt_of_eq_of_lt (show r x = 0 from hx) (up n), fun q => ?_⟩
  by_cases h : ∃ x ∈ U, (q, x) ∈ K
  · obtain ⟨x, hx, hK⟩ := h
    have le := low (q, x) hK
    change r x < u n at hx
    refine (integral_mono (hg q).integrableOn hf.integrableOn (bound q)).trans ?_
    rw [← integral_indicator op.measurableSet]
    change u n + (∫ x, if r x < u n then f x else 0 ∂μ) < b at hn
    change (∫ x, U.indicator f x ∂μ) ≤ drop q
    have e : U.indicator f = (fun x => if r x < u n then f x else 0) := by
      funext y
      by_cases hy : r y < u n <;> simp [Set.indicator, U, hy]
    rw [e]
    change b ≤ r x + drop q at le
    linarith
  · rw [← integral_indicator op.measurableSet]
    have e : U.indicator (g q) = 0 := by
      funext x
      by_cases hx : x ∈ U
      · exact (Set.indicator_of_mem hx _).trans (support q x fun hK => h ⟨x, hx, hK⟩)
      · exact Set.indicator_of_notMem hx _
    simp only [e, Pi.zero_apply, integral_zero]
    exact dn q
-- END READER modelCost_family

-- BEGIN READER modelCost_transfer
theorem modelCost_transfer (a c : ℝ) (f g : ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (lower : ∀ b < a, ∀ᶠ i in atTop, b ≤ f i)
    (compare : ∀ n, ∀ᶠ i in atTop, f i ≤ G n i)
    (first : ∀ n, Tendsto (G n) atTop (𝓝 (g n)))
    (second : Tendsto g atTop (𝓝 c)) : a ≤ c := by
  apply ge_of_tendsto second
  refine Eventually.of_forall fun n => ?_
  by_contra! h
  obtain ⟨b, h₁, h₂⟩ := exists_between h
  have hb : b ≤ g n := ge_of_tendsto (first n)
    ((lower b h₂).and (compare n) |>.mono fun _ h' => h'.1.trans h'.2)
  exact h₁.not_ge hb
-- END READER modelCost_transfer

-- BEGIN READER modelCost_bands
theorem modelCost_bands (G cost : ℕ → ℝ) (n : ℕ) (C B : ℝ) (hC : 0 ≤ C)
    (mono : Monotone G) (top : ∀ k, G k ≤ B)
    (band : ∀ i < n, cost i ≤ C * (G (i + 3) - G i)) :
    ∑ i ∈ Finset.range n, cost i ≤ 3 * C * (B - G 0) := by
  let H : ℕ → ℝ := fun i => G i + G (i + 1) + G (i + 2)
  have h : ∑ i ∈ Finset.range n, cost i ≤
      ∑ i ∈ Finset.range n, C * (H (i + 1) - H i) := by
    refine Finset.sum_le_sum fun i hi => (band i (Finset.mem_range.mp hi)).trans ?_
    exact le_of_eq (congrArg (C * ·) (show G (i + 3) - G i = H (i + 1) - H i by
      dsimp [H]
      ring))
  rw [← Finset.mul_sum, Finset.sum_range_sub] at h
  have bound : H n - H 0 ≤ 3 * (B - G 0) := by
    unfold H
    linarith [top n, top (n + 1), top (n + 2), mono (Nat.zero_le 1), mono (Nat.zero_le 2)]
  exact h.trans ((mul_le_mul_of_nonneg_left bound hC).trans_eq (by ring))
-- END READER modelCost_bands

-- BEGIN READER modelCost_area
theorem modelCost_area (g mass : ℝ) (e v : ℕ → Fin 3 → ℝ)
    (gap : ∀ n i, v n i ≤ 4 * e n i)
    (total : Tendsto (fun n => ∑ i, v n i) atTop (𝓝 mass))
    (energy : ∀ b > 2 * (g + 1), ∀ᶠ n in atTop, ∑ i, e n i ≤ b) :
    mass ≤ 8 * (g + 1) := by
  by_contra! h
  obtain ⟨b, hb, hm⟩ := exists_between (show 2 * (g + 1) < mass / 4 by linarith)
  refine hm.not_ge ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  apply le_of_tendsto total
  filter_upwards [energy b hb] with n hn
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => gap n i)
  rw [← Finset.mul_sum] at H
  linarith
-- END READER modelCost_area

-- BEGIN READER modelCost_chain
theorem modelCost_chain (P : ℕ → ℝ) (n : ℕ) (U B : ℝ)
    (step : ∀ j < n, P j ≤ P (j + 1) ∨ P j ≤ B + U / 2)
    (last : P n ≤ B + U / 2) : P 0 ≤ B + U / 2 := by
  induction n with
  | zero => exact last
  | succ n ih =>
    exact ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
      ((step n (Nat.lt_succ_self n)).elim (fun a => a.trans last) id)
-- END READER modelCost_chain

-- BEGIN READER modelCost_absorb
theorem modelCost_absorb (f g : ℕ → ℝ) (U B E : ℝ)
    (maximizing : Tendsto f atTop (𝓝 U))
    (initial : ∀ᶠ n in atTop, f n ≤ g n + E)
    (chains : ∀ a > 0, ∀ᶠ n in atTop, g n ≤ B + (U + a) / 2) :
    U ≤ 2 * (B + E) := by
  by_contra! h
  let a := (U - 2 * (B + E)) / 2
  have ha : 0 < a := half_pos (sub_pos.mpr h)
  have le : U ≤ B + (U + a) / 2 + E := le_of_tendsto maximizing
    ((initial.and (chains a ha)).mono fun _ h' => h'.1.trans (by linarith [h'.2]))
  dsimp [a] at le
  linarith
-- END READER modelCost_absorb

-- BEGIN READER modelCost_noLayers
theorem modelCost_noLayers (area radius : ℕ → ℝ) (m B : ℝ) (hm : 0 < m)
    (positive : ∀ᶠ i in atTop, m ≤ area i)
    (small : Tendsto radius atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < radius i)
    (bound : ∀ᶠ i in atTop, area i * (-Real.log (radius i)) ≤ B) : False := by
  have h := (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨small, pos⟩)).eventually
      (eventually_lt_atBot (min 0 (-(B / m))))
  obtain ⟨i, hi, h₁, h₂⟩ := (h.and (positive.and bound)).exists
  change Real.log (radius i) < _ at hi
  obtain ⟨l, r⟩ := lt_min_iff.mp hi
  have ht := mul_le_mul_of_nonneg_right h₁ (neg_nonneg.mpr l.le)
  have hg : B / m < -Real.log (radius i) := by linarith
  linarith [(div_lt_iff₀ hm).mp hg]
-- END READER modelCost_noLayers

-- BEGIN READER modelCost_neighborhood
theorem modelCost_neighborhood {I X : Type*} [TopologicalSpace X]
    (S : I → Set X) (ready : I → X → ℕ → Set X) (good : I → ℕ → Set X)
    (localize : ∀ i, ∀ p ∈ S i, ∀ n, ready i p n ∈ 𝓝 p)
    (exclude : ∀ i : ℕ → I, ∀ p y : ℕ → X,
      (∀ n, p n ∈ S (i n)) → (∀ n, y n ∈ ready (i n) (p n) n) →
      ∃ n, y n ∈ good (i n) n) :
    ∃ n, ∀ i, ∃ U : Set X, IsOpen U ∧ S i ⊆ U ∧ U ⊆ good i n := by
  suffices ∃ n, ∀ i, S i ⊆ interior (good i n) by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, fun i => ⟨_, isOpen_interior, hn i, interior_subset⟩⟩
  by_contra! bad
  have h : ∀ n, ∃ i p y, p ∈ S i ∧ y ∈ ready i p n ∧ y ∉ good i n := by
    intro n
    obtain ⟨i, hi⟩ := bad n
    obtain ⟨p, hp, hp'⟩ := Set.not_subset.mp hi
    by_contra! h'
    exact hp' (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (localize i p hp n) (fun y h => h' i p y hp h)))
  choose i p y hf using h
  obtain ⟨n, hn⟩ := exclude i p y (fun n => (hf n).1) (fun n => (hf n).2.1)
  exact (hf n).2.2 hn
-- END READER modelCost_neighborhood


-- BEGIN READER modelCost_moment
theorem modelCost_moment (moment mass energy n : ℝ) (hm : 0 ≤ moment) (he : 0 ≤ energy)
    (parts : moment / 2 ≤ n * mass + 2 * Real.sqrt moment * Real.sqrt energy) :
    moment ≤ 4 * n * mass + 16 * energy := by
  nlinarith [Real.sq_sqrt hm, Real.sq_sqrt he,
    sq_nonneg (Real.sqrt moment - 4 * Real.sqrt energy)]
-- END READER modelCost_moment

-- BEGIN READER modelCost_reilly
theorem modelCost_reilly (lam E α : ℝ) (positive : 0 < E) (penalty : 0 ≤ α)
    (e q a b : ℕ → ℝ) (energy : Tendsto e atTop (𝓝 E))
    (traceTerm : Tendsto a atTop (𝓝 E)) (error : Tendsto b atTop (𝓝 0))
    (square : ∀ n, 0 ≤ q n)
    (formula : ∀ n, e n / 2 ≤ 2 * lam * a n - α * q n + b n) : 1 / 4 ≤ lam := by
  have h : E / 2 ≤ 2 * lam * E + 0 := by
    refine le_of_tendsto_of_tendsto (energy.div_const 2) ((traceTerm.const_mul _).add error)
      (Eventually.of_forall fun i => ?_)
    linarith [formula i, mul_nonneg penalty (square i)]
  apply le_of_mul_le_mul_left _ positive
  linarith
-- END READER modelCost_reilly

-- BEGIN READER modelCost_openBound
theorem modelCost_openBound {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (bad singular V U : Set X) (cost : I → Measure X)
    (drop : I → ENNReal) (a b : ENNReal)
    (hv : IsOpen V) (hu : IsOpen U) (hbad : bad ⊆ V) (hs : singular ⊆ U)
    (regular : ∀ i, cost i V ≤ a * drop i) (near : ∀ i, cost i U ≤ b * drop i) :
    ∃ W : Set X, IsOpen W ∧ bad ∪ singular ⊆ W ∧ ∀ i, cost i W ≤ (a + b) * drop i := by
  refine ⟨V ∪ U, hv.union hu, Set.union_subset_union hbad hs, fun i => ?_⟩
  rw [add_mul]
  exact (measure_union_le _ _).trans (add_le_add (regular i) (near i))
-- END READER modelCost_openBound

-- BEGIN READER modelCost_mass
theorem modelCost_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) (hs : MeasurableSet S) (d : X → ℝ) (v a B : ℝ) (hv : 0 < v)
    (rad : ∀ x ∈ S, d x ^ 2 ≤ a ^ 2 * v)
    (hw : Integrable (fun x => Real.exp (-(d x ^ 2) / (4 * v))) μ)
    (reading : (∫ x, Real.exp (-(d x ^ 2) / (4 * v)) ∂μ) ≤ 4 * Real.pi * v * B) :
    μ.real S ≤ 4 * Real.pi * v * B * Real.exp (a ^ 2 / 4) := by
  let w := fun x => Real.exp (-(d x ^ 2) / (4 * v))
  have lower : (∫ _x in S, Real.exp (-(a ^ 2 / 4)) ∂μ) ≤ ∫ x in S, w x ∂μ := by
    refine setIntegral_mono_on (integrable_const _).integrableOn hw.integrableOn hs ?_
    intro x hx
    apply Real.exp_monotone
    apply (le_div_iff₀ (by linarith : 0 < 4 * v)).mpr
    linarith [rad x hx]
  have nn : 0 ≤ᵐ[μ] w := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have b := lower.trans ((setIntegral_le_integral hw nn).trans reading)
  rw [setIntegral_const, smul_eq_mul, Real.exp_neg, ← div_eq_mul_inv] at b
  exact (div_le_iff₀ (Real.exp_pos _)).mp b
-- END READER modelCost_mass

-- BEGIN READER modelCost_horizon
theorem modelCost_horizon (L r len : ℕ → ℝ) (grow : Tendsto L atTop atTop)
    (room : ∀ i, 6 * L i ^ 2 * r i ^ 2 ≤ len i) (V : ℝ) :
    ∀ᶠ i in atTop, ∀ v ≤ V, v * r i ^ 2 ≤ len i := by
  filter_upwards [grow.eventually (eventually_ge_atTop (max V 1))] with i hi
  obtain ⟨hv, hone⟩ := max_le_iff.mp hi
  intro v h
  exact le_trans (mul_le_mul_of_nonneg_right (show v ≤ 6 * L i ^ 2 by nlinarith)
    (sq_nonneg (r i))) (room i)
-- END READER modelCost_horizon

-- BEGIN READER modelCost_clip
theorem modelCost_clip (r a b u t : ℝ) (left : a ≤ u - 2 * t) (right : u ≤ b) :
    min (Real.sqrt t) (min r (min (Real.sqrt (u - t - a)) (Real.sqrt (b - (u - t))))) =
      min (Real.sqrt t) r := by
  rw [← min_assoc]
  exact min_eq_left ((min_le_left _ _).trans (le_min (Real.sqrt_le_sqrt (by linarith))
    (Real.sqrt_le_sqrt (by linarith))))
-- END READER modelCost_clip

/-- Choose a finite chain of regular observation lags. Only lags below
three times the target have to be available. -/
-- BEGIN READER modelCost_regularChain
theorem modelCost_regularChain (τ h : ℝ) (pos : 0 < τ) (small : τ < h)
    (regular : ℝ → Prop) (start : regular τ)
    (full : ∀ᵐ s : ℝ, 0 < s → s < 3 * h → regular s) :
    ∃ (v : ℕ → ℝ) (N : ℕ), v 0 = τ ∧ h ≤ v N ∧
      (∀ i ≤ N, 0 < v i ∧ v i < 3 * h ∧ regular (v i)) ∧
      ∀ i < N, v i < h ∧ 2 * v i < v (i + 1) ∧ v (i + 1) < 3 * v i := by
  classical
  have extend (t : ℝ) : ∃ s : ℝ, 2 * t ≤ s ∧
      (0 < t → t < h → 2 * t < s ∧ s < 3 * t ∧ regular s) := by
    by_cases ht : 0 < t ∧ t < h
    · have nz : volume (Set.Ioo (2 * t) (3 * t)) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [ht.1]))
      obtain ⟨s, ⟨lo, hi⟩, hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nz
        (ae_restrict_of_ae full)
      exact ⟨s, lo.le, fun _ _ => ⟨lo, hi, hs (by linarith [ht.1]) (by linarith [ht.2])⟩⟩
    exact ⟨2 * t, le_rfl, fun a b => (ht ⟨a, b⟩).elim⟩
  choose f hf using extend
  let v (i : ℕ) := f^[i] τ
  have next (i : ℕ) : v (i + 1) = f (v i) := Function.iterate_succ_apply' f i τ
  have lower (i : ℕ) : 2 ^ i * τ ≤ v i := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      rw [pow_succ, next]
      linarith [(hf (v i)).1]
  have reach : ∃ i, h ≤ v i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (h / τ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨i, ((div_lt_iff₀ pos).mp hi).le.trans (lower i)⟩
  let N := Nat.find reach
  have before (i : ℕ) (hi : i < N) : v i < h := lt_of_not_ge (Nat.find_min reach hi)
  have vp (i : ℕ) : 0 < v i := lt_of_lt_of_le (by positivity) (lower i)
  have step (i : ℕ) (hi : i < N) :
      2 * v i < v (i + 1) ∧ v (i + 1) < 3 * v i ∧ regular (v (i + 1)) := by
    rw [next]
    exact (hf (v i)).2 (vp i) (before i hi)
  refine ⟨v, N, rfl, Nat.find_spec reach, ?_, fun i hi =>
    ⟨before i hi, (step i hi).1, (step i hi).2.1⟩⟩
  rintro (_ | i) hi
  · exact ⟨pos, show τ < 3 * h by linarith, start⟩
  · have ih : i < N := hi
    exact ⟨vp _, (step i ih).2.1.trans (by linarith [before i ih]), (step i ih).2.2⟩
-- END READER modelCost_regularChain

-- BEGIN READER modelCost_finalLag
theorem modelCost_finalLag (e s : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (pos : ∀ i, 0 < e i)
    (band : ∀ i, Real.sqrt (e i) ≤ s i ∧ s i ≤ 3 * Real.sqrt (e i)) :
    Tendsto s atTop (𝓝 0) ∧ Tendsto (fun i => e i / s i) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => Real.sqrt (e i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp he
  have sp := fun i => (Real.sqrt_pos_of_pos (pos i)).trans_le (band i).1
  have hi : Tendsto (fun i => 3 * Real.sqrt (e i)) atTop (𝓝 0) := by
    simpa using ht.const_mul 3
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le ht hi (fun i => (band i).1)
    (fun i => (band i).2), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (div_pos (pos i) (sp i)).le) ?_
  intro i
  apply (div_le_iff₀ (sp i)).mpr
  simpa only [Real.mul_self_sqrt (pos i).le] using
    mul_le_mul_of_nonneg_left (band i).1 (Real.sqrt_nonneg (e i))
-- END READER modelCost_finalLag

-- BEGIN READER modelCost_stop
theorem modelCost_stop (P : ℕ → ℝ) (N : ℕ) (regular : ℕ → Prop)
    (step : ∀ i < N, P i ≤ P (i + 1) ∨ regular i) (last : regular N) :
    ∃ i ≤ N, regular i ∧ P 0 ≤ P i := by
  by_contra! avoid
  have grow : ∀ j ≤ N, P 0 ≤ P j := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have h := ih (Nat.le_of_succ_le hj)
      rcases step j hj with up | ok
      · exact h.trans up
      · exact False.elim ((avoid j (Nat.le_of_succ_le hj) ok).not_ge h)
  exact (avoid N le_rfl last).not_ge (grow N le_rfl)
-- END READER modelCost_stop

/-- Keep one mixed loss throughout a finite chain. Three Gaussian readings
absorb the overlap of consecutive lag bands, so conversion to the raw
loss costs only the two endpoint errors. -/
-- BEGIN READER modelCost_telescope
theorem modelCost_telescope (N : ℕ) (v : ℕ → ℝ) (F L Θ : ℝ → ℝ)
    (C B err : ℝ) (hC : 0 ≤ C) (stop : ℕ → Prop) (last : stop N)
    (pos : ∀ i ≤ N, 0 < v i)
    (growth : ∀ i < N, 2 * v i ≤ v (i + 1))
    (mono : MonotoneOn Θ (Set.Ioc 0 (2 * v N)))
    (mass : ∀ s ∈ Set.Ioc 0 (2 * v N), 0 ≤ Θ s ∧ Θ s ≤ B)
    (close : ∀ i ≤ N, |L (v i) - F (v i)| ≤ err)
    (step : ∀ i < N, L (v i) ≤ L (v (i + 1)) +
        C * (Θ (2 * v (i + 1)) - Θ (v i / 2)) ∨ stop i) :
    ∃ i ≤ N, stop i ∧ F (v 0) ≤ F (v i) + 2 * err + 3 * C * B := by
  let P (i : ℕ) := L (v i) + C * (Θ (v i / 2) + Θ (v i) + Θ (2 * v i))
  have upper (i : ℕ) (hi : i ≤ N) : v i ≤ v N := by
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => linarith [pos j (Nat.le_of_lt hj), growth j hj]
  have band (i : ℕ) (hi : i ≤ N) :
      v i / 2 ∈ Set.Ioc 0 (2 * v N) ∧ v i ∈ Set.Ioc 0 (2 * v N) ∧
      2 * v i ∈ Set.Ioc 0 (2 * v N) := by
    have a := pos i hi
    have b := upper i hi
    simp only [Set.mem_Ioc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨a, by linarith⟩, by linarith, by linarith⟩
  have advance (i : ℕ) (hi : i < N) : P i ≤ P (i + 1) ∨ stop i := by
    rcases step i hi with h | h
    · left
      obtain ⟨_, h1, h2⟩ := band i hi.le
      obtain ⟨h3, h4, _⟩ := band (i + 1) hi
      have a := mul_le_mul_of_nonneg_left (mono h1 h3 (by linarith [growth i hi])) hC
      have b := mul_le_mul_of_nonneg_left (mono h2 h4 (growth i hi)) hC
      dsimp [P]
      linarith
    exact Or.inr h
  obtain ⟨i, hi, hstop, hp⟩ := modelCost_stop P N stop advance last
  have costs (j : ℕ) (hj : j ≤ N) : F (v j) - err ≤ P j ∧
      P j ≤ F (v j) + err + 3 * C * B := by
    obtain ⟨h1, h2, h3⟩ := band j hj
    have a := mass _ h1
    have b := mass _ h2
    have c := mass _ h3
    have below := mul_le_mul_of_nonneg_left (add_nonneg (add_nonneg a.1 b.1) c.1) hC
    have above := mul_le_mul_of_nonneg_left (add_le_add (add_le_add a.2 b.2) c.2) hC
    obtain ⟨lo, up⟩ := abs_le.mp (close j hj)
    dsimp [P]
    constructor <;> linarith
  exact ⟨i, hi, hstop, by linarith [(costs 0 (Nat.zero_le N)).1, (costs i hi).2]⟩
-- END READER modelCost_telescope

-- BEGIN READER modelCost_six
theorem modelCost_six (x : Fin 3 → ℝ) (far : 64 ≤ ∑ j, x j ^ 2) :
    ∃ p : Fin 3 × Bool, 12 * Real.exp (-(∑ j, x j ^ 2) / 4) ≤
      Real.exp (-(∑ j, (x j - if p.1 = j then (if p.2 then 4 else -4) else 0) ^ 2) / 4) := by
  have axis : ∃ i, 4 ≤ |x i| := by
    by_contra! small
    have bound : (∑ j, x j ^ 2) ≤ ∑ _j : Fin 3, (16 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨l, u⟩ := abs_lt.mp (small i)
      nlinarith
    simp at bound
    linarith
  obtain ⟨i, hi⟩ := axis
  have sign : ∃ b : Bool, (x i - (if b then 4 else -4)) ^ 2 ≤ x i ^ 2 - 16 := by
    rcases le_abs.mp hi with h | h
    · exact ⟨true, by simp; linarith⟩
    · exact ⟨false, by simp; linarith⟩
  obtain ⟨b, hb⟩ := sign
  refine ⟨(i, b), ?_⟩
  let d : ℝ := if b then 4 else -4
  have gain : (∑ j, (x j - if i = j then d else 0) ^ 2) ≤ (∑ j, x j ^ 2) - 16 := by
    have c : ∀ j, (x j - if i = j then d else 0) ^ 2 ≤
        x j ^ 2 - if i = j then 16 else 0 := by
      intro j
      by_cases h : i = j
      · subst j
        simpa [d] using hb
      · simp [h]
    simpa [Finset.sum_sub_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => c j)
  have e2 : 4 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]
  have e4 : 12 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith
  refine (mul_le_mul_of_nonneg_right e4 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_monotone
  change 4 + _ ≤ -(∑ j, (x j - if i = j then d else 0) ^ 2) / 4
  linarith
-- END READER modelCost_six

-- BEGIN READER modelCost_integralSum
theorem modelCost_integralSum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f h : X → ℝ) (g : Fin 3 × Bool → X → ℝ)
    (hf : Integrable f μ) (hh : Integrable h μ) (hg : ∀ i, Integrable (g i) μ)
    (pos : ∀ᵐ x ∂μ, 0 ≤ h x ∧ ∀ i, 0 ≤ g i x)
    (split : ∀ᵐ x ∂μ, f x ≤ h x ∨ ∃ i, 12 * f x ≤ g i x) :
    ∫ x, f x ∂μ ≤ (∫ x, h x ∂μ) + (∑ i, ∫ x, g i x ∂μ) / 12 := by
  have ig := fun i (_ : i ∈ Finset.univ) => hg i
  have upper : (∫ x, f x ∂μ) ≤ ∫ x, h x + (∑ i, g i x) / 12 ∂μ := by
    refine integral_mono_ae hf (hh.add ((integrable_finsetSum _ ig).div_const 12)) ?_
    filter_upwards [pos, split] with x hp hx
    change f x ≤ h x + (∑ i, g i x) / 12
    have hn := fun i (_ : i ∈ Finset.univ) => hp.2 i
    rcases hx with hx | ⟨i, hi⟩
    · linarith [show 0 ≤ ∑ i, g i x from Finset.sum_nonneg hn]
    · linarith [hp.1, Finset.single_le_sum (f := fun j => g j x) hn (Finset.mem_univ i)]
  rw [integral_add hh ((integrable_finsetSum _ ig).div_const 12), integral_div,
    integral_finsetSum _ ig] at upper
  exact upper
-- END READER modelCost_integralSum

-- BEGIN READER modelCost_splitIntegral
theorem modelCost_splitIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f h : X → ℝ) (g : Fin 3 × Bool → X → ℝ) (q : ℝ)
    (hf : Integrable f μ) (hh : Integrable h μ) (hg : ∀ i, Integrable (g i) μ)
    (pos : ∀ᵐ x ∂μ, 0 ≤ h x ∧ ∀ i, 0 ≤ g i x)
    (split : ∀ᵐ x ∂μ, f x ≤ h x ∨ ∃ i, 12 * f x ≤ g i x)
    (budget : ∀ i, ∫ x, g i x ∂μ ≤ q) :
    ∫ x, f x ∂μ ≤ (∫ x, h x ∂μ) + q / 2 := by
  have upper := modelCost_integralSum μ f h g hf hh hg pos split
  have total : (∑ i, ∫ x, g i x ∂μ) ≤ ∑ _ : Fin 3 × Bool, q :=
    Finset.sum_le_sum fun i _ => budget i
  simp [Fintype.card_prod] at total
  linarith
-- END READER modelCost_splitIntegral

-- BEGIN READER modelCost_translationSum
theorem modelCost_translationSum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → Fin 3 → ℝ) (w h : X → ℝ)
    (nonneg : ∀ᵐ y ∂μ, 0 ≤ w y ∧ 0 ≤ h y)
    (inside : ∀ᵐ y ∂μ, (∑ j, x y j ^ 2) < 64 →
      w y * Real.exp (-(∑ j, x y j ^ 2) / 4) ≤ h y)
    (hh : Integrable h μ)
    (orig : Integrable (fun y => w y * Real.exp (-(∑ j, x y j ^ 2) / 4)) μ)
    (shift : Fin 3 × Bool → X → ℝ)
    (formula : ∀ i y, shift i y = w y * Real.exp
      (-(∑ j, (x y j - if i.1 = j then (if i.2 then 4 else -4) else 0) ^ 2) / 4))
    (hg : ∀ i, Integrable (shift i) μ) :
    (∫ y, w y * Real.exp (-(∑ j, x y j ^ 2) / 4) ∂μ) ≤
      (∫ y, h y ∂μ) + (∑ i, ∫ y, shift i y ∂μ) / 12 := by
  refine modelCost_integralSum μ _ h shift orig hh hg ?_ ?_
  · filter_upwards [nonneg] with y hy
    refine ⟨hy.2, fun i => ?_⟩
    rw [formula]
    exact mul_nonneg hy.1 (Real.exp_pos _).le
  · filter_upwards [nonneg, inside] with y hy near
    rcases lt_or_ge (∑ j, x y j ^ 2) 64 with small | far
    · exact Or.inl (near small)
    obtain ⟨i, hi⟩ := modelCost_six (x y) far
    right
    refine ⟨i, ?_⟩
    rw [formula, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hi hy.1
-- END READER modelCost_translationSum

-- BEGIN READER modelCost_translates
theorem modelCost_translates {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → Fin 3 → ℝ) (w h : X → ℝ) (q : ℝ)
    (nonneg : ∀ᵐ y ∂μ, 0 ≤ w y ∧ 0 ≤ h y)
    (inside : ∀ᵐ y ∂μ, (∑ j, x y j ^ 2) < 64 →
      w y * Real.exp (-(∑ j, x y j ^ 2) / 4) ≤ h y)
    (hh : Integrable h μ)
    (orig : Integrable (fun y => w y * Real.exp (-(∑ j, x y j ^ 2) / 4)) μ)
    (shift : Fin 3 × Bool → X → ℝ)
    (formula : ∀ i y, shift i y = w y * Real.exp
      (-(∑ j, (x y j - if i.1 = j then (if i.2 then 4 else -4) else 0) ^ 2) / 4))
    (hg : ∀ i, Integrable (shift i) μ)
    (budget : ∀ i, ∫ y, shift i y ∂μ ≤ q) :
    (∫ y, w y * Real.exp (-(∑ j, x y j ^ 2) / 4) ∂μ) ≤ (∫ y, h y ∂μ) + q / 2 := by
  have upper := modelCost_translationSum μ x w h nonneg inside hh orig shift formula hg
  have total : (∑ i, ∫ y, shift i y ∂μ) ≤ ∑ _ : Fin 3 × Bool, q :=
    Finset.sum_le_sum fun i _ => budget i
  simp [Fintype.card_prod] at total
  linarith
-- END READER modelCost_translates

-- BEGIN READER modelCost_shiftSize
theorem modelCost_shiftSize (d d' w v : ℝ) (hd : 0 ≤ d') (hw : 0 ≤ w)
    (hv : 0 ≤ v) (shift : d' ≤ d + 4 * Real.sqrt v) :
    d' ^ 2 + w + v ≤ 2 * (d ^ 2 + w) + 33 * v := by
  have b := mul_self_le_mul_self hd shift
  nlinarith [Real.sq_sqrt hv, sq_nonneg (d - 4 * Real.sqrt v)]
-- END READER modelCost_shiftSize

/-- Iterate the six spatial translations. The size of the neighborhood is allowed
to decrease at each step. Only the initial bound may depend on the fixed flow. -/
-- BEGIN READER modelCost_movingPole
theorem modelCost_movingPole {X : Type*} (e F : X → ℝ) (C Q r : ℝ) (hr : 0 < r)
    (unit : r ≤ 1) (pos : ∀ x, 0 ≤ e x)
    (initial : ∀ x, e x < r → F x ≤ Q)
    (step : ∀ x, e x < r → ∃ (v : ℝ) (z : Fin 3 × Bool → X),
      v ≤ 3 * Real.sqrt (e x) ∧ (∀ i, e (z i) ≤ 2 * e x + 33 * v) ∧
      F x ≤ C + (∑ i, F (z i)) / 12)
    (n : ℕ) :
    ∀ x, e x < 10201 * (r / 10201) ^ (2 ^ n : ℕ) →
      F x ≤ 2 * C + (Q - 2 * C) * (1 / 2) ^ n := by
  let ρ (k : ℕ) := 10201 * (r / 10201) ^ (2 ^ k : ℕ)
  have start : ρ 0 = r := by simp [ρ]; ring
  have next (k : ℕ) : ρ (k + 1) = (ρ k / 101) ^ 2 := by
    unfold ρ
    rw [pow_succ 2, pow_mul]
    ring
  have bounds (k : ℕ) : 0 < ρ k ∧ ρ k ≤ r := by
    induction k with
    | zero => rw [start]; exact ⟨hr, le_rfl⟩
    | succ k ih =>
      rw [next]
      have h := ih.2.trans unit
      have hp := ih.1
      exact ⟨by positivity, by nlinarith [ih.2, mul_le_mul_of_nonneg_left h hp.le]⟩
  change ∀ x, e x < ρ n → _
  induction n with
  | zero =>
    intro x hx
    rw [start] at hx
    simpa using initial x hx
  | succ n ih =>
    intro x hx
    obtain ⟨v, z, small, size, compare⟩ := step x (hx.trans_le (bounds _).2)
    have hx1 := (hx.trans_le (bounds _).2).trans_le unit
    rw [next] at hx
    have root : Real.sqrt (e x) < ρ n / 101 := by
      rw [Real.sqrt_lt (pos x) (by linarith [(bounds n).1])]
      exact hx
    have sq := Real.sq_sqrt (pos x)
    have le : e x ≤ Real.sqrt (e x) := by
      have a := Real.sqrt_nonneg (e x)
      have b : Real.sqrt (e x) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left b a]
    have total := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      ih (z i) (by linarith [size i])
    simp [Fintype.card_prod] at total
    rw [pow_succ, one_div, inv_pow]
    linarith
-- END READER modelCost_movingPole

/-- A joint bound at all sufficiently small admissible data. A nonempty family
and a positive lower bound on the lag are both unnecessary. -/
-- BEGIN READER modelCost_uniformLoss
theorem modelCost_uniformLoss {X : Type*} (e F : X → ℝ) (C Q r : ℝ) (hr : 0 < r)
    (unit : r ≤ 1) (pos : ∀ x, 0 ≤ e x)
    (initial : ∀ x, e x < r → F x ≤ Q)
    (step : ∀ x, e x < r → ∃ (v : ℝ) (z : Fin 3 × Bool → X),
      v ≤ 3 * Real.sqrt (e x) ∧ (∀ i, e (z i) ≤ 2 * e x + 33 * v) ∧
      F x ≤ C + (∑ i, F (z i)) / 12) :
    ∀ ε > 0, ∃ δ > 0, ∀ x, e x < δ → F x ≤ 2 * C + ε := by
  intro ε hε
  have lim : Tendsto (fun n : ℕ => (Q - 2 * C) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul (Q - 2 * C)
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨10201 * (r / 10201) ^ (2 ^ n : ℕ), by positivity, fun x hx => ?_⟩
  exact (modelCost_movingPole e F C Q r hr unit pos initial step n x hx).trans
    (add_le_add le_rfl hn.le)
-- END READER modelCost_uniformLoss

-- BEGIN READER modelCost_localBound
theorem modelCost_localBound {X : Type*} (l : Filter X) [l.NeBot]
    (f : X → ℝ) (C : ℝ) (hn : ∀ᶠ x in l, 0 ≤ f x)
    (finite : ∃ q : ℝ, ∀ᶠ x in l, f x ≤ q)
    (improve : ∀ q : ℝ, (∀ᶠ x in l, f x ≤ q) → ∀ᶠ x in l, f x ≤ C + q / 2) :
    ∀ ε > 0, ∀ᶠ x in l, f x ≤ 2 * C + ε := by
  let S := {q : ℝ | ∀ᶠ x in l, f x ≤ q}
  have ne : S.Nonempty := finite
  have below : BddBelow S := by
    refine ⟨0, fun q hq => ?_⟩
    obtain ⟨x, h1, h2⟩ := (hn.and hq).exists
    exact h1.trans h2
  have lim : sInf S ≤ 2 * C := by
    by_contra! h
    obtain ⟨q, hq, small⟩ := exists_lt_of_csInf_lt ne
      (show sInf S < 2 * sInf S - 2 * C by linarith)
    have mem : C + q / 2 ∈ S := improve q hq
    linarith [csInf_le below mem]
  intro ε he
  obtain ⟨q, hq, small⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < 2 * C + ε by linarith)
  exact Filter.Eventually.mono hq fun _ h => le_trans h small.le
-- END READER modelCost_localBound

-- BEGIN READER modelCost_commonLag
theorem modelCost_commonLag (R : ℝ) (hR : 0 < R) (good : ℕ → ℝ → Prop)
    (regular : ∀ i, ∀ᵐ w : ℝ, good i w) :
    ∃ w : ℝ, R ^ 2 < w ∧ w < 2 * R ^ 2 ∧ ∀ i, good i w := by
  have pos : volume (Set.Ioo (R ^ 2) (2 * R ^ 2)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by nlinarith))
  have all : ∀ᵐ w : ℝ, ∀ i, good i w := ae_all_iff.mpr regular
  obtain ⟨w, hw, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae_restrict_of_ae all)
  exact ⟨w, hw.1, hw.2, h⟩
-- END READER modelCost_commonLag

-- BEGIN READER modelCost_secondScale
theorem modelCost_secondScale {ι : Type*} [Finite ι] (R L : ℕ → ℝ)
    (large : Tendsto R atTop atTop) (horizon : Tendsto L atTop atTop)
    (good : ℕ → ℝ → Prop) (regular : ∀ i, ∀ᵐ w : ℝ, good i w)
    (bound : ι → ℝ) (stationary : ℕ → ι → ℝ)
    (slice : ℕ → ℕ → ℝ → ι → ℝ)
    (outer : ∀ j, ∀ᶠ k in atTop, bound j < stationary k j)
    (inner : ∀ k, ∀ᵐ w : ℝ, ∀ j, 0 < w → bound j < stationary k j →
      ∀ᶠ i in atTop, bound j < slice i k w j)
    (M : ℝ) :
    ∃ k w, M < R k ∧ 0 < R k ∧ R k ^ 2 < w ∧ w < 2 * R k ^ 2 ∧
      (∀ j, bound j < stationary k j) ∧ (∀ i, good i w) ∧
      ∀ᶠ i in atTop, 2 * R k < L i ∧ w < L i ^ 2 ∧
        ∀ j, bound j < slice i k w j := by
  have together : ∀ᶠ k in atTop, ∀ j, bound j < stationary k j :=
    eventually_all.mpr outer
  obtain ⟨k, hk, tests⟩ :=
    ((large.eventually (eventually_gt_atTop (max M 0))).and together).exists
  obtain ⟨hM, hR⟩ := max_lt_iff.mp hk
  let admissible := fun i w => good i w ∧ ∀ j, 0 < w → bound j < stationary k j →
    ∀ᶠ n in atTop, bound j < slice n k w j
  obtain ⟨w, lo, hi, hw⟩ := modelCost_commonLag (R k) hR admissible
    (fun i => (regular i).and (inner k))
  refine ⟨k, w, hM, hR, lo, hi, tests, fun i => (hw i).1, ?_⟩
  have late : ∀ᶠ i in atTop, ∀ j, bound j < slice i k w j :=
    eventually_all.mpr fun j => (hw 0).2 j (lt_of_le_of_lt (sq_nonneg _) lo) (tests j)
  filter_upwards [horizon.eventually (eventually_gt_atTop (2 * R k)), late] with i h t
  exact ⟨h, by nlinarith, t⟩
-- END READER modelCost_secondScale

-- BEGIN READER modelCost_diskNet
theorem modelCost_diskNet {X : Type*} [MetricSpace X] {K : Set X} (compact : IsCompact K)
    (d : ℝ) (hd : 0 < d) :
    ∃ Z : Finset K, K ⊆ ⋃ z ∈ Z, Metric.ball (z : X) (d / 16) := by
  apply compact.elim_finite_subcover (fun z : K => Metric.ball (z : X) (d / 16))
    (fun _ => Metric.isOpen_ball)
  intro x hx
  exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity)⟩
-- END READER modelCost_diskNet

-- BEGIN READER modelCost_netRadius
theorem modelCost_netRadius {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {ι : Type*} (z : ι → X)
    (d : ℝ) (hd : 0 < d) (heavy : ∀ j,
      3 / 2 * Real.pi * d ^ 2 < μ.real (Metric.ball (z j) (7 * d / 8)))
    (x : X) (r : ℝ) (near : ∃ j, dist x (z j) < d / 16)
    (graph : d < r → μ.real (Metric.ball x d) ≤ 5 / 4 * Real.pi * d ^ 2) :
    r ≤ d := by
  obtain ⟨j, hj⟩ := near
  rw [dist_comm] at hj
  have inc : Metric.ball (z j) (7 * d / 8) ⊆ Metric.ball x d :=
    Metric.ball_subset_ball' (by linarith)
  have lb := (heavy j).trans_le (measureReal_mono inc)
  by_contra! h
  have pos : 0 < Real.pi * d ^ 2 := by positivity
  linarith [graph h]
-- END READER modelCost_netRadius

-- BEGIN READER modelCost_windowKernel
theorem modelCost_windowKernel (a v : ℝ) (ha : a ^ 2 ≤ 1) (hv : 1 ≤ v) (hv' : v ≤ 2) :
    1 / (16 * Real.pi) ≤ Real.exp (-(a ^ 2) / (4 * v)) / (4 * Real.pi * v) := by
  have hp := Real.pi_pos
  have h : -(1 / 4 : ℝ) ≤ -(a ^ 2) / (4 * v) :=
    (le_div_iff₀ (by linarith : 0 < 4 * v)).mpr (by linarith)
  have he : 1 / 2 ≤ Real.exp (-(a ^ 2) / (4 * v)) := by
    linarith [Real.add_one_le_exp (-(a ^ 2) / (4 * v))]
  have h0 : 0 < v := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right he hp.le, mul_le_mul_of_nonneg_left hv' hp.le]
-- END READER modelCost_windowKernel

-- BEGIN READER modelCost_tubeLoss
theorem modelCost_tubeLoss {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (U : Set X) (hu : MeasurableSet U)
    (a r : X → ℝ) (v Q : ℝ) (hv : 1 ≤ v) (hv' : v ≤ 2) (hQ : 0 ≤ Q)
    (mass : Real.pi / 4 ≤ μ.real U)
    (small : ∀ᵐ x ∂μ, x ∈ U → a x ^ 2 ≤ 1 ∧ 0 < r x ∧
      r x ≤ Real.exp (-(64 * (Q + 1))))
    (hi : Integrable (fun x => max 0 (Real.log (Real.sqrt v / r x)) *
      (Real.exp (-(a x ^ 2) / (4 * v)) / (4 * Real.pi * v))) μ) :
    Q + 1 ≤ ∫ x, max 0 (Real.log (Real.sqrt v / r x)) *
      (Real.exp (-(a x ^ 2) / (4 * v)) / (4 * Real.pi * v)) ∂μ := by
  let f := fun x => max 0 (Real.log (Real.sqrt v / r x)) *
    (Real.exp (-(a x ^ 2) / (4 * v)) / (4 * Real.pi * v))
  let c := 64 * (Q + 1) * (1 / (16 * Real.pi))
  have hp := Real.pi_pos
  have h0 : 0 < v := by linarith
  have lower : (∫ _x in U, c ∂μ) ≤ ∫ x in U, f x ∂μ := by
    refine setIntegral_mono_on_ae (integrable_const _).integrableOn hi.integrableOn hu ?_
    filter_upwards [small] with x hx
    intro hu'
    obtain ⟨ha, hr, ht⟩ := hx hu'
    have hlog := Real.log_le_log hr ht
    rw [Real.log_exp] at hlog
    have hs : 1 ≤ Real.sqrt v := (Real.le_sqrt (by norm_num) h0.le).mpr (by simpa)
    have hbig : 64 * (Q + 1) ≤ Real.log (Real.sqrt v / r x) := by
      rw [Real.log_div (by linarith) hr.ne']
      linarith [Real.log_nonneg hs]
    exact mul_le_mul (hbig.trans (le_max_right _ _)) (modelCost_windowKernel _ _ ha hv hv')
      (by positivity) (le_max_left _ _)
  have nn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun x => by
    exact mul_nonneg (le_max_left _ _) (by positivity)
  calc
    Q + 1 = Real.pi / 4 * c := by unfold c; field_simp; ring
    _ ≤ μ.real U * c := mul_le_mul_of_nonneg_right mass (by unfold c; positivity)
    _ = ∫ _x in U, c ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := lower.trans (setIntegral_le_integral hi nn)
-- END READER modelCost_tubeLoss

-- BEGIN READER modelCost_testArea
theorem modelCost_testArea {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] (U : Set X) (hU : MeasurableSet U)
    (f : X → ℝ) (h : ∀ x, f x ≤ U.indicator (fun _ => (1 : ℝ)) x)
    (hf : ∀ i, Integrable f (μ i)) (m b : ℝ) (hb : b < m)
    (weak : Tendsto (fun i => ∫ x, f x ∂μ i) atTop (𝓝 m)) :
    ∀ᶠ i in atTop, b < (μ i).real U := by
  filter_upwards [weak.eventually (lt_mem_nhds hb)] with i hi
  have dom := integral_mono (hf i) ((integrable_const (1 : ℝ)).indicator hU) h
  rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one] at dom
  exact lt_of_lt_of_le hi dom
-- END READER modelCost_testArea

-- BEGIN READER modelCost_changeLag
theorem modelCost_changeLag (R w a r : ℝ) (hR : 0 < R) (lo : R ^ 2 < w)
    (hi : w < 2 * R ^ 2) :
    1 < w / R ^ 2 ∧ w / R ^ 2 < 2 ∧
    (R ^ 2)⁻¹ * (max 0 (Real.log (Real.sqrt (w / R ^ 2) / (r / R))) *
      (Real.exp (-((a / R) ^ 2) / (4 * (w / R ^ 2))) /
        (4 * Real.pi * (w / R ^ 2)))) =
    max 0 (Real.log (Real.sqrt w / r)) *
      (Real.exp (-(a ^ 2) / (4 * w)) / (4 * Real.pi * w)) := by
  have hw : 0 < w := lt_trans (by positivity) lo
  refine ⟨(one_lt_div (by positivity)).mpr lo, (div_lt_iff₀ (by positivity)).mpr hi, ?_⟩
  have hr : Real.sqrt (w / R ^ 2) / (r / R) = Real.sqrt w / r := by
    rw [Real.sqrt_div hw.le, Real.sqrt_sq hR.le, div_div_div_cancel_right₀ hR.ne']
  have ha : -((a / R) ^ 2) / (4 * (w / R ^ 2)) = -(a ^ 2) / (4 * w) := by
    field_simp
  rw [hr, ha]
  field_simp
-- END READER modelCost_changeLag

-- BEGIN READER modelCost_areaMap
theorem modelCost_areaMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (T : X → Y) (hT : Measurable T) (R : ℝ)
    (f : X → ℝ) (g : Y → ℝ) (hg : AEStronglyMeasurable g (μ.map T))
    (formula : ∀ᵐ x ∂μ, (R ^ 2)⁻¹ * g (T x) = f x) :
    (∫ y, g y ∂(ENNReal.ofReal ((R ^ 2)⁻¹) • μ.map T)) = ∫ x, f x ∂μ := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_map hT.aemeasurable hg, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae formula
-- END READER modelCost_areaMap

-- BEGIN READER modelCost_noThickCover
theorem modelCost_noThickCover {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (z : ι → X) (U : Set X) (hu : MeasurableSet U)
    (a r : X → ℝ) (v Q d : ℝ) (hv : 1 ≤ v) (hv' : v ≤ 2) (hQ : 0 ≤ Q)
    (hd : d = Real.exp (-(64 * (Q + 1)))) (mass : Real.pi / 4 ≤ μ.real U)
    (geometry : ∀ᵐ x ∂μ, x ∈ U → a x ^ 2 ≤ 1 ∧ 0 < r x ∧
      (∃ j, dist x (z j) < d / 16) ∧
      (d < r x → μ.real (Metric.ball x d) ≤ 5 / 4 * Real.pi * d ^ 2))
    (hi : Integrable (fun x => max 0 (Real.log (Real.sqrt v / r x)) *
      (Real.exp (-(a x ^ 2) / (4 * v)) / (4 * Real.pi * v))) μ)
    (cost : (∫ x, max 0 (Real.log (Real.sqrt v / r x)) *
      (Real.exp (-(a x ^ 2) / (4 * v)) / (4 * Real.pi * v)) ∂μ) ≤ Q) :
    ∃ j, μ.real (Metric.ball (z j) (7 * d / 8)) ≤ 3 / 2 * Real.pi * d ^ 2 := by
  by_contra! heavy
  have low : Q + 1 ≤ Q := by
    refine le_trans (modelCost_tubeLoss μ U hu a r v Q hv hv' hQ mass ?_ hi) cost
    filter_upwards [geometry] with x hx
    intro mem
    obtain ⟨ha, hr, near, graph⟩ := hx mem
    have pos : 0 < d := hd.symm ▸ Real.exp_pos _
    exact ⟨ha, hr, (modelCost_netRadius μ z d pos heavy x (r x) near graph).trans_eq hd⟩
  linarith
-- END READER modelCost_noThickCover

-- BEGIN READER modelCost_planeIntegral
theorem modelCost_planeIntegral (v : ℝ) (hv : 0 < v) :
    (∫ x : ℝ × ℝ, Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * v)) /
      (4 * Real.pi * v)) = 1 := by
  let b := 1 / (4 * v)
  have hb : 0 < b := by unfold b; positivity
  have split : ∀ x : ℝ × ℝ, Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * v)) =
      Real.exp (-b * x.1 ^ 2) * Real.exp (-b * x.2 ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    unfold b
    ring
  simp_rw [split]
  rw [Measure.volume_eq_prod, integral_div, integral_prod_mul
    (fun x : ℝ => Real.exp (-b * x ^ 2)) (fun y : ℝ => Real.exp (-b * y ^ 2)),
    integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]
  unfold b
  field_simp
-- END READER modelCost_planeIntegral

-- BEGIN READER modelCost_leftDensity
theorem modelCost_leftDensity (a t : ℝ) (p q : ℕ) (G : ℝ → ℝ)
    (slices : ∀ v > 0, t - v ≠ a →
      G v = (if t - v < a then (p : ℝ) else (q : ℝ)) *
        ∫ x : ℝ × ℝ, Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * v)) / (4 * Real.pi * v)) :
    Tendsto G (𝓝[>] 0) (𝓝 (if t ≤ a then (p : ℝ) else (q : ℝ))) := by
  apply tendsto_const_nhds.congr'
  by_cases h : t ≤ a
  · filter_upwards [self_mem_nhdsWithin] with v hv
    have pos : 0 < v := hv
    have past : t - v < a := by linarith
    rw [slices v pos past.ne, modelCost_planeIntegral v pos, ite_eq_left past,
      ite_eq_left h, mul_one]
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (lt_of_not_ge h))] with v hv
    have future : a < t - v := by linarith [hv.2]
    rw [slices v hv.1 future.ne', modelCost_planeIntegral v hv.1, ite_eq_right future.not_gt,
      ite_eq_right h, mul_one]
-- END READER modelCost_leftDensity

-- BEGIN READER modelCost_jumpOrder
theorem modelCost_jumpOrder (past now future C : ℝ)
    (left : ∀ᶠ h in 𝓝[>] (0 : ℝ), now ≤ past + C * h)
    (right : ∀ᶠ h in 𝓝[>] (0 : ℝ), future ≤ now + C * h) :
    future ≤ now ∧ now ≤ past := by
  have hz : Tendsto (fun h : ℝ => C * h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
  constructor
  · simpa using ge_of_tendsto (tendsto_const_nhds.add hz) right
  · simpa using ge_of_tendsto (tendsto_const_nhds.add hz) left
-- END READER modelCost_jumpOrder

-- BEGIN READER modelCost_weightJump
theorem modelCost_weightJump {X : Type*} [MeasurableSpace X] (plane : Measure X)
    (μ : ℝ → Measure X) (a : ℝ) (p q : ℕ) (drop : q < p)
    (past : ∀ t < a, μ t = p • plane) (future : ∀ t > a, μ t = q • plane)
    (f : X → ℝ) (pos : 0 < ∫ x, f x ∂plane) :
    ¬ ContinuousAt (fun t => ∫ x, f x ∂μ t) a := by
  intro cont
  have mult (n : ℕ) : (∫ x, f x ∂(n • plane)) = (n : ℝ) * ∫ x, f x ∂plane := by
    rw [← Nat.cast_smul_eq_nsmul ENNReal, integral_smul_measure, ENNReal.toReal_natCast,
      smul_eq_mul]
  have l : Tendsto (fun t => ∫ x, f x ∂μ t) (𝓝[<] a) (𝓝 ((p : ℝ) * ∫ x, f x ∂plane)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [past t ht, mult]
  have r : Tendsto (fun t => ∫ x, f x ∂μ t) (𝓝[>] a) (𝓝 ((q : ℝ) * ∫ x, f x ∂plane)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [future t ht, mult]
  have l' := tendsto_nhds_unique l (cont.tendsto.mono_left nhdsWithin_le_nhds)
  have r' := tendsto_nhds_unique r (cont.tendsto.mono_left nhdsWithin_le_nhds)
  exact (mul_lt_mul_of_pos_right (by exact_mod_cast drop : (q : ℝ) < p) pos).ne
    (r'.trans l'.symm)
-- END READER modelCost_weightJump

-- BEGIN READER modelCost_chordLength
theorem modelCost_chordLength (b l mid : ℝ) (hb : 0 < b) (nonneg : 0 ≤ mid)
    (midpoint : mid ≤ b ^ 2 / 2 - 99 * l ^ 2 / 800) : l < 3 * b := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ l + 3 * b by linarith)]
-- END READER modelCost_chordLength

-- BEGIN READER modelCost_tilt
theorem modelCost_tilt (κ b l c : ℝ) (hk : 0 ≤ κ) (hb : 0 < b) (hl : 0 ≤ l)
    (short : l < 3 * b) (small : κ * b ≤ 1 / 100)
    (normals : 2 - 2 * c ≤ (κ * l) ^ 2) :
    1 - (3 * κ * b) ^ 2 / 2 ≤ c ∧ 9 / 10 < c - κ * l := by
  have h : κ * l ≤ 3 * κ * b := by
    linarith [mul_le_mul_of_nonneg_left short.le hk]
  have pos : 0 ≤ κ * l := mul_nonneg hk hl
  have sq := pow_le_pow_left₀ pos h 2
  have small' : 3 * κ * b ≤ 3 / 100 := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * κ * b) small' 2
  constructor <;> linarith
-- END READER modelCost_tilt

-- BEGIN READER modelCost_centralDensity
theorem modelCost_centralDensity (κ D : ℝ) (input : ℝ → ℝ → ℕ → ℝ)
    (localReading : ℝ → ℝ → ℝ)
    (density : ∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (localReading b) (𝓝[>] 0) (𝓝 D))
    (weak : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝[>] (0 : ℝ),
      Tendsto (input b v) atTop (𝓝 (localReading b v)))
    (project : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝[>] (0 : ℝ),
      ∀ᶠ i in atTop, (1 - (3 * κ * b) ^ 2 / 2) * input b v i ≤ 1) :
    D ≤ 1 := by
  let J := fun b : ℝ => 1 - (3 * κ * b) ^ 2 / 2
  have hJ : Tendsto J (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous J := by unfold J; fun_prop
    simpa [J] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hd : Tendsto (fun b => J b * D) (𝓝[>] 0) (𝓝 D) := by
    simpa using hJ.mul_const D
  apply le_of_tendsto hd
  filter_upwards [density, weak, project] with b hb hw hp
  apply le_of_tendsto (hb.const_mul (J b))
  filter_upwards [hw, hp] with v hv he
  exact le_of_tendsto (hv.const_mul (J b)) he
-- END READER modelCost_centralDensity

-- BEGIN READER modelCost_pastMultiplicity
theorem modelCost_pastMultiplicity {X : Type*} [MeasurableSpace X] (plane : Measure X)
    (μ : ℝ → Measure X) (a : ℝ) (p q : ℕ) (drop : q < p)
    (past : ∀ t < a, μ t = p • plane) (future : ∀ t > a, μ t = q • plane)
    (unit : (p : ℝ) = 1 → ∃ f : X → ℝ, 0 < (∫ x, f x ∂plane) ∧
      ContinuousAt (fun t => ∫ x, f x ∂μ t) a) :
    2 ≤ p := by
  by_contra! h
  have one : p = 1 := by omega
  obtain ⟨f, hf, hc⟩ := unit (by simp [one])
  exact modelCost_weightJump plane μ a p q drop past future f hf hc
-- END READER modelCost_pastMultiplicity

-- BEGIN READER modelCost_markedWeights
theorem modelCost_markedWeights (a : ℝ) (p q : ℕ) (D : ℝ → ℝ)
    (past : ∀ t ≤ a, D t = p) (future : ∀ t > a, D t = q)
    (central : ∀ t : ℝ, -1 < t → t ≤ 0 → D t ≤ 1)
    (origin : 1 ≤ D 0) (multiple : 2 ≤ p) :
    a ≤ -1 ∧ q = 1 := by
  have time : a ≤ -1 := by
    by_contra! h
    have le := central (min a 0) (lt_min h (by norm_num)) (min_le_right _ _)
    rw [past _ (min_le_left _ _)] at le
    have : p ≤ 1 := by exact_mod_cast le
    omega
  have eq := le_antisymm (central 0 (by norm_num) le_rfl) origin
  rw [future 0 (by linarith)] at eq
  exact ⟨time, by exact_mod_cast eq⟩
-- END READER modelCost_markedWeights

-- BEGIN READER modelCost_pinTime
theorem modelCost_pinTime (a : ℝ) (r : ℕ → ℝ) (time : a ≤ -1)
    (normal : Tendsto r atTop (𝓝 1))
    (smooth : ∀ R : ℝ, 1 < R → a < -(R ^ 2) → ∀ᶠ i in atTop, R ≤ r i) :
    a = -1 := by
  refine le_antisymm time ?_
  by_contra! h
  have gap : 1 < Real.sqrt (-a) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  obtain ⟨R, hR, hR'⟩ := exists_between gap
  have inside := (Real.lt_sqrt (show 0 ≤ R by linarith)).mp hR'
  exact hR.not_ge (ge_of_tendsto normal (smooth R hR (by linarith)))
-- END READER modelCost_pinTime

-- BEGIN READER modelCost_markedPlane
theorem modelCost_markedPlane {X : Type*} [MeasurableSpace X] (plane : Measure X)
    (μ : ℝ → Measure X) (K : ℝ → X → ℝ) (D : ℝ → ℝ)
    (a : ℝ) (p q : ℕ) (drop : q < p)
    (past : ∀ t < a, μ t = p • plane) (future : ∀ t > a, μ t = q • plane)
    (coords : ∀ v > 0, (∫ x, K v x ∂plane) =
      ∫ x : ℝ × ℝ, Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * v)) / (4 * Real.pi * v))
    (density : ∀ t, Tendsto (fun v => ∫ x, K v x ∂μ (t - v)) (𝓝[>] 0) (𝓝 (D t)))
    (unit : D a = 1 → ∃ f : X → ℝ, 0 < (∫ x, f x ∂plane) ∧
      ContinuousAt (fun t => ∫ x, f x ∂μ t) a)
    (central : ∀ t : ℝ, -1 < t → t ≤ 0 → D t ≤ 1) (origin : 1 ≤ D 0)
    (r : ℕ → ℝ) (normal : Tendsto r atTop (𝓝 1))
    (smooth : ∀ R : ℝ, 1 < R → a < -(R ^ 2) → ∀ᶠ i in atTop, R ≤ r i) :
    a = -1 ∧ 2 ≤ p ∧ q = 1 := by
  have formula (t : ℝ) : D t = if t ≤ a then (p : ℝ) else (q : ℝ) := by
    apply tendsto_nhds_unique (density t)
    apply modelCost_leftDensity a t p q
    intro v hv hne
    have scale (n : ℕ) : (∫ x, K v x ∂(n • plane)) =
        (n : ℝ) * ∫ x, K v x ∂plane := by
      rw [← Nat.cast_smul_eq_nsmul ENNReal, integral_smul_measure, ENNReal.toReal_natCast,
        smul_eq_mul]
    rcases hne.lt_or_gt with h | h
    · rw [past _ h, scale, coords v hv, ite_eq_left h]
    · rw [future _ h, scale, coords v hv, ite_eq_right h.not_gt]
  have left (t : ℝ) (ht : t ≤ a) : D t = p := by rw [formula, ite_eq_left ht]
  have right (t : ℝ) (ht : a < t) : D t = q := by rw [formula, ite_eq_right ht.not_ge]
  have hp := modelCost_pastMultiplicity plane μ a p q drop past future
    (fun h => unit ((left a le_rfl).trans h))
  obtain ⟨time, hq⟩ := modelCost_markedWeights a p q D left right central origin hp
  exact ⟨modelCost_pinTime a r time normal smooth, hp, hq⟩
-- END READER modelCost_markedPlane
/-- Locate a terminal time up to which the past hypothesis holds. In the
application time is projected to the time axis, B is the set of violating
regular points, and Past b means the almost-everywhere genus bound before b. -/
-- BEGIN READER modelCost_pastTime
theorem modelCost_pastTime {X : Type*} [TopologicalSpace X] (time : X → ℝ)
    (B : Set X) (p : X) (close : p ∈ closure B) (cont : ContinuousAt time p)
    (I : Set ℝ) (hp : time p ∈ I) (Past : ℝ → Prop)
    (earlier : ∀ a b, a < b → Past b → Past a)
    (exhaust : (∀ a < time p, Past a) → Past (time p))
    (witness : ∀ x ∈ B, ∃ b ∈ I, time x < b ∧ Past b) :
    ∃ b ∈ I, time p ≤ b ∧ Past b ∧ p ∈ closure (B ∩ {x | time x ≤ b}) := by
  have near := mem_closure_iff_frequently.mp close
  by_cases h : ∃ x ∈ B, time p ≤ time x
  · obtain ⟨x, hx, ht⟩ := h
    obtain ⟨b, hb, hxb, past⟩ := witness x hx
    have lt := ht.trans_lt hxb
    refine ⟨b, hb, lt.le, past, mem_closure_iff_frequently.mpr ?_⟩
    exact (near.and_eventually (cont.eventually (gt_mem_nhds lt))).mono
      (fun y hy => ⟨hy.1, le_of_lt hy.2⟩)
  · push Not at h
    refine ⟨time p, hp, le_rfl, exhaust ?_, closure_mono (s := B) ?_ close⟩
    · intro a ha
      obtain ⟨x, hx, ht⟩ := (near.and_eventually (cont.eventually (lt_mem_nhds ha))).exists
      obtain ⟨b, _, hxb, past⟩ := witness x hx
      exact earlier a b (lt_trans ht hxb) past
    · exact fun x hx => ⟨hx, (h x hx).le⟩
-- END READER modelCost_pastTime

/-- At a singular point the local radius vanishes. Choose one violating
regular point controlling all admissible observation lags up to L² in units
of its own radius. T indexes the actual admissible observations. -/
-- BEGIN READER modelCost_choosePole
theorem modelCost_choosePole {X T : Type*} [TopologicalSpace X]
    (B : Set X) (p : X) (close : p ∈ closure B)
    (e₀ r : X → ℝ) (cont : ContinuousAt e₀ p) (reg : ContinuousAt r p)
    (base : e₀ p = 0) (sing : r p = 0)
    (e F : T → ℝ) (C Q δ : ℝ) (hδ : 0 < δ)
    (unit : δ ≤ 1) (pos : ∀ x, 0 ≤ e x)
    (initial : ∀ x, e x < δ → F x ≤ Q)
    (step : ∀ x, e x < δ → ∃ (v : ℝ) (z : Fin 3 × Bool → T),
      v ≤ 3 * Real.sqrt (e x) ∧ (∀ i, e (z i) ≤ 2 * e x + 33 * v) ∧
      F x ≤ C + (∑ i, F (z i)) / 12)
    (L : ℝ) (U : Set X) (near : U ∈ 𝓝 p) :
    ∃ y ∈ B ∩ U, ∀ v : ℝ, v ≤ L ^ 2 → ∀ x : T,
      e x = e₀ y + r y ^ 2 * v → F x ≤ 2 * C + 1 := by
  obtain ⟨d, hd, bound⟩ := modelCost_uniformLoss e F C Q δ hδ unit pos initial step 1 one_pos
  have c : ContinuousAt (fun y => e₀ y + (r y) ^ 2 * L ^ 2) p :=
    cont.add ((reg.pow 2).mul continuousAt_const)
  have h : e₀ p + r p ^ 2 * L ^ 2 < d := by simpa [base, sing] using hd
  have small : ∀ᶠ y in 𝓝 p, e₀ y + r y ^ 2 * L ^ 2 < d := c.eventually (gt_mem_nhds h)
  obtain ⟨y, hy, hu, ht⟩ := ((mem_closure_iff_frequently.mp close).and_eventually
    ((show ∀ᶠ y in 𝓝 p, y ∈ U from near).and small)).exists
  refine ⟨y, ⟨hy, hu⟩, fun v hv x hx => bound x ?_⟩
  rw [hx]
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (sq_nonneg _))) ht
-- END READER modelCost_choosePole

/-- At a fixed regular observation time a lower mass bound on a finite
union, and strict mass tests on the larger balls, contradict an upper
bound on the logarithmic loss. No limit or passage to moving slices occurs
in this step. -/
-- BEGIN READER modelCost_diskTests
theorem modelCost_diskTests {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (o : X) (r : X → ℝ) (v Q : ℝ) (hv : 1 ≤ v) (hv' : v ≤ 2) (hQ : 0 ≤ Q)
    {ι : Type*} (z : ι → X) (inside : ∀ j, dist (z j) o ≤ 1 / 2) :
    let d := Real.exp (-(64 * (Q + 1)))
    let U := ⋃ j, Metric.ball (z j) (d / 16)
    let f := fun x => max 0 (Real.log (Real.sqrt v / r x)) *
      (Real.exp (-(dist x o ^ 2) / (4 * v)) / (4 * Real.pi * v))
    Real.pi / 4 ≤ μ.real U →
    (∀ j, 3 / 2 * Real.pi * d ^ 2 < μ.real (Metric.ball (z j) (7 * d / 8))) →
    (∀ᵐ x ∂μ, x ∈ U → 0 < r x ∧
      (d < r x → μ.real (Metric.ball x d) ≤ 5 / 4 * Real.pi * d ^ 2)) →
    Integrable f μ → Q < ∫ x, f x ∂μ := by
  intro d U f mass heavy graph hi
  have hd : 0 < d := Real.exp_pos _
  have hu : MeasurableSet U := (isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet
  have small : ∀ᵐ x ∂μ, x ∈ U → dist x o ^ 2 ≤ 1 ∧ 0 < r x ∧ r x ≤ d := by
    filter_upwards [graph] with x hx
    intro h
    obtain ⟨hr, area⟩ := hx h
    have near : ∃ j, x ∈ Metric.ball (z j) (d / 16) := Set.mem_iUnion.mp h
    obtain ⟨j, hball⟩ := near
    have hj := Metric.mem_ball.mp hball
    have le : d ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdist : dist x o ≤ 1 := by linarith [inside j, dist_triangle x (z j) o]
    exact ⟨by nlinarith [dist_nonneg (x := x) (y := o)], hr,
      modelCost_netRadius μ z d hd heavy x (r x) ⟨j, hj⟩ area⟩
  exact lt_of_lt_of_le (lt_add_one Q)
    (modelCost_tubeLoss μ U hu (fun x => dist x o) r v Q hv hv' hQ mass small hi)
-- END READER modelCost_diskTests


-- BEGIN READER modelCost_profileCap
theorem modelCost_profileCap {B t r z : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (ratio : r ≤ 5 / 6)
    (quad : 4 * z ≤ 2 * B * t - t ^ 2 / 2) :
    z ≤ 3 * B * (min t (4 * B) - min (r * t) (4 * B)) := by
  have h : r * t ≤ (5 / 6) * t := mul_le_mul_of_nonneg_right ratio ht
  rcases le_total t (4 * B) with small | large
  · rw [min_eq_left small, min_eq_left (show r * t ≤ 4 * B by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h hB, sq_nonneg t]
  · rw [min_eq_right large]
    have hz : z ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_right large ht]
    exact hz.trans (mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_right _ _)))
-- END READER modelCost_profileCap

-- BEGIN READER modelCost_profileExcess
theorem modelCost_profileExcess (w E g C u : ℝ) (positive : 0 ≤ g)
    (bound : g ≤ C) (hu : 0 ≤ u) (kernel : g * w = Real.exp E)
    (exponent : 1 - w + w * E ≤ u) : g - 1 ≤ C * u := by
  have h : (-E + 1) * Real.exp E ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-E))
      (Real.exp_pos E).le).trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← kernel] at h
  calc
    g - 1 ≤ g * (1 - w + w * E) := by linarith
    _ ≤ g * u := mul_le_mul_of_nonneg_left exponent positive
    _ ≤ C * u := mul_le_mul_of_nonneg_right bound hu
-- END READER modelCost_profileExcess

-- BEGIN READER modelCost_profileSum
theorem modelCost_profileSum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (G U : ℕ → X → ℝ) (K : ℝ)
    (hf : Integrable f μ) (hg : ∀ j, Integrable (G (j + 1)) μ)
    (step : ∀ᵐ x ∂μ, ∀ j, G (j + 1) x - f x ≤ U j x - U (j + 1) x)
    (ends : ∀ᵐ x ∂μ, ∀ n, U 0 x - U n x ≤ K * f x) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((∫ x, G (j + 1) x ∂μ) - ∫ x, f x ∂μ) ≤
      K * ∫ x, f x ∂μ := by
  have h := fun j (_ : j ∈ Finset.range N) => (hg j).sub hf
  have eq (j : ℕ) : (∫ x, G (j + 1) x ∂μ) - ∫ x, f x ∂μ =
      ∫ x, (G (j + 1) - f) x ∂μ := (integral_sub (hg j) hf).symm
  simp_rw [eq]
  rw [← integral_finsetSum _ h, ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ h) (hf.const_mul K) ?_
  filter_upwards [step, ends] with x hs he
  change ∑ j ∈ Finset.range N, (G (j + 1) x - f x) ≤ K * f x
  refine (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) => hs j)).trans ?_
  have tel := Finset.sum_range_sub (fun j => -U j x) N
  simp only [neg_sub_neg] at tel
  rw [tel]
  exact he N
-- END READER modelCost_profileSum

-- BEGIN READER modelCost_profileChain
theorem modelCost_profileChain (I c : ℕ → ℝ) (C P d : ℝ)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (one : c 0 = 1)
    (pos : ∀ j, 0 ≤ c j) (ratio : ∀ j, c (j + 1) ≤ 5 * (c j - c (j + 1)))
    (step : ∀ j, I j ≤ I (j + 1) + C * (d + c (j + 1) * P)) (n : ℕ) :
    I 0 ≤ I n + C * (n * d + 5 * P) := by
  have h : ∀ j, I 0 ≤ I j + C * (j * d + 5 * (1 - c j) * P) := by
    intro j
    induction j with
    | zero => simp [one]
    | succ j ih =>
      push_cast
      linarith [step j, mul_le_mul_of_nonneg_left (ratio j) (mul_nonneg hC hP)]
  linarith [h n, mul_nonneg (mul_nonneg hC (pos n)) hP]
-- END READER modelCost_profileChain

-- BEGIN READER modelCost_profileAverage
theorem modelCost_profileAverage (I : ℕ → ℝ) (M C K P d : ℝ) (hC : 0 ≤ C)
    (hd : 0 ≤ d)
    (chain : ∀ n : ℕ, I 0 ≤ I n + C * (n * d + 5 * P))
    (total : ∀ N : ℕ, ∑ j ∈ Finset.range N, (I (j + 1) - M) ≤ K * M)
    (N : ℕ) : N * (I 0 - M - C * (N * d + 5 * P)) ≤ K * M := by
  have h : ∑ _j ∈ Finset.range N, (I 0 - M - C * (N * d + 5 * P)) ≤
      ∑ j ∈ Finset.range N, (I (j + 1) - M) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have le : ((j + 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    linarith [chain (j + 1), mul_le_mul_of_nonneg_right le (mul_nonneg hC hd)]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h.trans (total N)
-- END READER modelCost_profileAverage

-- BEGIN READER modelCost_profileBound
theorem modelCost_profileBound (M C K d I : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hd : 0 ≤ d) (drop : d ≤ M)
    (avg : ∀ N : ℕ, N * (I - M - C * (N * d + 5 * Real.sqrt (M * d))) ≤ K * M) :
    I ≤ M + (K + 7 * C) * Real.sqrt (M * d) := by
  rcases hd.eq_or_lt with z | pos
  · subst d
    simp only [mul_zero, Real.sqrt_zero, sub_zero, add_zero] at avg ⊢
    by_contra! hi
    obtain ⟨n, hn⟩ := exists_nat_gt (K * M / (I - M))
    exact (avg n).not_gt ((div_lt_iff₀ (sub_pos.mpr hi)).mp hn)
  let P := Real.sqrt (M * d)
  have hm := pos.trans_le drop
  have hp : 0 < P := Real.sqrt_pos.2 (mul_pos hm pos)
  have sq : P ^ 2 = M * d := Real.sq_sqrt (mul_pos hm pos).le
  have small : d ≤ P := (Real.le_sqrt pos.le (mul_pos hm pos).le).2 (by
    simpa [pow_two] using mul_le_mul_of_nonneg_right drop pos.le)
  let n := ⌈M / P⌉₊
  have lower : M ≤ n * P := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have upper : (n : ℝ) < M / P + 1 := Nat.ceil_lt_add_one (div_pos hm hp).le
  have npos : 0 < (n : ℝ) := by
    exact (div_pos hm hp).trans_le (Nat.le_ceil _)
  have upper' : ((n : ℝ) - 1) * P < M :=
    (lt_div_iff₀ hp).mp (by linarith)
  have nd : n * d ≤ 2 * P := by
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_right upper'.le pos.le,
      mul_le_mul_of_nonneg_right small hp.le]
  apply le_of_mul_le_mul_left _ npos
  change (n : ℝ) * I ≤ (n : ℝ) * (M + (K + 7 * C) * P)
  have step : (n : ℝ) * (I - M - C * (n * d + 5 * P)) ≤ K * M := avg n
  linarith [mul_le_mul_of_nonneg_left lower hK,
    mul_le_mul_of_nonneg_left nd (mul_nonneg npos.le hC)]
-- END READER modelCost_profileBound

end RicciFlow.MeanCurvature
