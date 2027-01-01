/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests and limits in compactness for Brakke flows

These lemmas concern estimates, subsequence tests and limiting inequalities.
In particular they do not assert compactness or a geometric regularity theorem.
-/

open Filter MeasureTheory
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER limit_square_cost
theorem limit_square_cost (a b : ℝ) :
    2 * a * b - b ^ 2 ≤ a ^ 2 ∧
    2 * a * b - b ^ 2 ≤ 2 * a ^ 2 - b ^ 2 / 2 := by
  constructor
  · nlinarith [sq_nonneg (a - b)]
  · nlinarith [sq_nonneg (2 * a - b)]
-- END READER limit_square_cost

-- BEGIN READER limit_time_squeeze
theorem limit_time_squeeze (m : ℕ → ℝ) (x : ℝ)
    (neighbors : ∀ ε : ℝ, 0 < ε → ∃ a b : ℕ → ℝ, ∃ A B : ℝ,
      Tendsto a atTop (𝓝 A) ∧ Tendsto b atTop (𝓝 B) ∧
      x - ε < A ∧ B < x + ε ∧ ∀ᶠ n in atTop, a n ≤ m n ∧ m n ≤ b n) :
    Tendsto m atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h⟩ := neighbors ε hε
  filter_upwards [ha.eventually (lt_mem_nhds hA), hb.eventually (gt_mem_nhds hB), h]
    with n han hbn hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2]
-- END READER limit_time_squeeze

-- BEGIN READER limit_radial_cost
theorem limit_radial_cost (s k : ℝ) :
    2 * s ^ 2 - k * s ≥ s ^ 2 - k ^ 2 / 4 := by
  nlinarith [sq_nonneg (2 * s - k)]
-- END READER limit_radial_cost

-- BEGIN READER limit_lower_area
theorem limit_lower_area (p m e : ℝ) (radial : p ≤ 3 * m + e / 4)
    (small : e ≤ 2 * p) : p / 6 ≤ m := by
  linarith
-- END READER limit_lower_area

-- BEGIN READER limit_good_squares
theorem limit_good_squares {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (k : ℝ) (hg : Integrable g μ)
    (hs : Integrable (fun x => g x ^ 2) μ)
    (bound : ∀ᵐ x ∂μ, |g x| ≤ 4 * k) :
    (∫ x, g x ^ 2 ∂μ) ≤ 4 * k * ∫ x, |g x| ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae hs (hg.abs.const_mul _)
  filter_upwards [bound] with x hx
  simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))
-- END READER limit_good_squares

-- BEGIN READER limit_integer_weight
theorem limit_integer_weight (m : ℕ → ℕ) (θ : ℝ)
    (h : Tendsto (fun n => (m n : ℝ)) atTop (𝓝 θ)) :
    ∃ k : ℕ, θ = k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h (1/2) (by norm_num))
  have near (n : ℕ) (hn : N ≤ n) : |(m n : ℝ) - θ| < 1/2 := by
    simpa only [Real.dist_eq] using hN n hn
  have eq : ∀ᶠ n in atTop, (m n : ℝ) = (m N : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have ha := abs_lt.mp (near n hn)
    have hb := abs_lt.mp (near N le_rfl)
    rcases lt_trichotomy (m n) (m N) with hl | he | hr
    · have : (m n : ℝ) + 1 ≤ m N := by exact_mod_cast hl
      linarith
    · rw [he]
    · have : (m N : ℝ) + 1 ≤ m n := by exact_mod_cast hr
      linarith
  exact ⟨m N, tendsto_nhds_unique h (tendsto_const_nhds.congr' (eq.mono (fun _ he => he.symm)))⟩
-- END READER limit_integer_weight

-- BEGIN READER limit_energy_tail
theorem limit_energy_tail (C : ℝ) (bad : ℕ → ℝ)
    (bound : ∀ M : ℝ, 0 < M → ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ n, 0 ≤ bad n ∧ M * (bad n - d n) ≤ C) :
    Tendsto bad atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * |C| / ε)
  have pos : 0 < (M : ℝ) := lt_of_le_of_lt (by positivity) hM
  obtain ⟨d, hd, he⟩ := bound M pos
  filter_upwards [hd.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))]
    with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he n).1]
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith [mul_lt_mul_of_pos_left hn pos, (div_lt_iff₀ hε).mp hM, le_abs_self C, (he n).2]
-- END READER limit_energy_tail

-- BEGIN READER limit_test_integral
theorem limit_test_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : ℕ → α → ℝ) (g w : α → ℝ)
    (meas : ∀ n, AEStronglyMeasurable (v n) μ)
    (dom : Integrable g μ) (bound : ∀ n, ∀ᵐ t ∂μ, ‖v n t‖ ≤ g t)
    (conv : ∀ᵐ t ∂μ, Tendsto (fun n => v n t) atTop (𝓝 (w t))) :
    Tendsto (fun n => ∫ t, v n t ∂μ) atTop (𝓝 (∫ t, w t ∂μ)) := by
  exact tendsto_integral_of_dominated_convergence g meas dom bound conv
-- END READER limit_test_integral

-- BEGIN READER limit_quadratic_dual
theorem limit_quadratic_dual (u z g : ℝ) (hu : 0 ≤ u) :
    u * z ^ 2 - u * (2 * g * z - g ^ 2) = u * (z - g) ^ 2 ∧
    u * (2 * g * z - g ^ 2) ≤ u * z ^ 2 := by
  constructor
  · ring
  · exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z - g)]) hu
-- END READER limit_quadratic_dual

-- BEGIN READER limit_brakke_duality
theorem limit_brakke_duality {ι : Type*} (a b f : ℕ → ℝ) (A B F E : ℝ)
    (q : ι → ℕ → ℝ) (Q : ι → ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hf : Tendsto f atTop (𝓝 F)) (hq : ∀ i, Tendsto (q i) atTop (𝓝 (Q i)))
    (flow : ∀ i n, b n - a n + q i n ≤ f n)
    (least : ∀ L, (∀ i, Q i ≤ L) → E ≤ L) :
    B - A + E ≤ F := by
  have h : E ≤ F - (B - A) := by
    apply least
    intro i
    have := le_of_tendsto_of_tendsto' ((hb.sub ha).add (hq i)) hf (flow i)
    linarith
  linarith
-- END READER limit_brakke_duality

-- BEGIN READER limit_gap_neighborhood
theorem limit_gap_neighborhood (F θ : ℕ → ℝ) (a η : ℝ)
    (ha : a < 1 + η) (hf : Tendsto F atTop (𝓝 a))
    (mono : ∀ n, θ n ≤ F n) (gap : ∀ n, θ n = 1 ∨ 1 + η ≤ θ n) :
    ∀ᶠ n in atTop, θ n = 1 := by
  filter_upwards [hf.eventually (gt_mem_nhds ha)] with n hn
  exact (gap n).resolve_right (not_le.mpr (lt_of_le_of_lt (mono n) hn))
-- END READER limit_gap_neighborhood

-- BEGIN READER limit_cutoff_max
theorem limit_cutoff_max (u C D : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (peak : u ^ 2 ≤ C + D * u) : u ≤ D + C + 1 := by
  by_contra! h
  nlinarith [mul_pos (show 0 < u by linarith) (show 0 < u - D - 1 by linarith)]
-- END READER limit_cutoff_max

-- BEGIN READER limit_defect_zero
theorem limit_defect_zero (D : ℕ → ℝ) (d : ℝ)
    (hd : Tendsto D atTop (𝓝 d)) (nonneg : 0 ≤ d)
    (bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, D n + 1 ≤ 1 + ε) :
    d = 0 := by
  apply le_antisymm _ nonneg
  by_contra! h
  have h' := le_of_tendsto hd (show ∀ᶠ n in atTop, D n ≤ d / 2 from
    (bound (d / 2) (by linarith)).mono (fun _ he => by linarith))
  linarith
-- END READER limit_defect_zero

/-- Exclude bounded loss along any sequence approaching a point of B. For
each threshold k an open exhaustion then works for all late indices. -/
-- BEGIN READER limit_open_loss
theorem limit_open_loss {X : Type*} [MetricSpace X] (B : Set X)
    (S : ℕ → Set X) (f : ℕ → X → ℝ) (k : ℝ)
    (avoid : ∀ x ∈ B, ∀ (a : ℕ → ℕ) (y : ℕ → X), Tendsto a atTop atTop →
      Tendsto y atTop (𝓝 x) → (∀ n, y n ∈ S (a n)) → (∀ n, f (a n) (y n) < k) → False) :
    B ⊆ ⋃ n : ℕ, interior {x | ∀ i ≥ n, x ∈ S i → k ≤ f i x} := by
  intro x hx
  by_contra bad
  have witnesses : ∀ n : ℕ, ∃ y : X, ∃ i ≥ n, dist y x < 1 / ((n : ℝ) + 1) ∧
      y ∈ S i ∧ f i y < k := by
    intro n
    by_contra! h
    apply bad
    refine Set.mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Metric.mem_nhds_iff.mpr ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro y hy i hi hS
    exact h y i hi (Metric.mem_ball.mp hy) hS
  choose y a h using witnesses
  have grow : Tendsto a atTop atTop := tendsto_atTop_mono (fun n => (h n).1) tendsto_id
  have lim : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h n).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact avoid x hx a y grow lim (fun n => (h n).2.2.1) (fun n => (h n).2.2.2)
-- END READER limit_open_loss

/-- Transfer a bound on loss to an open set where all late inputs have
loss at least k. Weak convergence enters via its open-set inequality. -/
-- BEGIN READER limit_open_mass
theorem limit_open_mass {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ℕ → Measure X) [∀ i, IsFiniteMeasure (μ i)] (ν : Measure X)
    (S : ℕ → Set X) (f : ℕ → X → ℝ) (C k : ℝ) (hk : 0 < k)
    (full : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i)
    (nn : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ f i x) (fin : ∀ i, Integrable (f i) (μ i))
    (loss : ∀ i, ∫ x, f i x ∂μ i ≤ C)
    (weak : ∀ U : Set X, IsOpen U → ∀ b < ν.real U, ∀ᶠ i in atTop, b < (μ i).real U)
    (U : Set X) (hu : IsOpen U) (high : ∀ᶠ i in atTop, ∀ x ∈ U ∩ S i, k ≤ f i x) :
    ν.real U ≤ C / k := by
  by_contra! h
  obtain ⟨i, hm, hi⟩ := ((weak U hu (C / k) h).and high).exists
  have le : (∫ _ in U, k ∂μ i) ≤ ∫ x in U, f i x ∂μ i := by
    refine setIntegral_mono_on_ae (integrable_const _).integrableOn
      (fin i).integrableOn hu.measurableSet ?_
    filter_upwards [full i] with x hx
    exact fun hU => hi x ⟨hU, hx⟩
  rw [setIntegral_const, smul_eq_mul] at le
  exact (not_lt.mpr (le.trans ((setIntegral_le_integral (fin i) (nn i)).trans (loss i))))
    ((div_lt_iff₀ hk).mp hm)
-- END READER limit_open_mass

/-- If every limit of regular points of uniformly positive radius belongs
to G, an integral bound on the logarithmic loss makes G a full-measure set.
The measures can incorporate the Gaussian weight of a single fixed slice. -/
-- BEGIN READER limit_log_regular
theorem limit_log_regular {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ℕ → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (ν : Measure X) [IsFiniteMeasure ν] (S : ℕ → Set X) (G : Set X)
    (r : ℕ → X → ℝ) (R C : ℝ) (hR : 0 < R)
    (full : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i) (pos : ∀ i, ∀ x ∈ S i, 0 < r i x)
    (graphs : ∀ x : X, ∀ (a : ℕ → ℕ) (y : ℕ → X), Tendsto a atTop atTop →
      Tendsto y atTop (𝓝 x) → (∀ n, y n ∈ S (a n)) →
      (∃ d > 0, ∀ n, d ≤ r (a n) (y n)) → x ∈ G)
    (weak : ∀ U : Set X, IsOpen U → ∀ b < ν.real U, ∀ᶠ i in atTop, b < (μ i).real U) :
    let f := fun i x => max 0 (Real.log (R / r i x))
    (∀ i, Integrable (f i) (μ i)) → (∀ i, ∫ x, f i x ∂μ i ≤ C) → ν Gᶜ = 0 := by
  intro f fin loss
  rw [← measureReal_eq_zero_iff]
  by_contra h
  have m : 0 < ν.real Gᶜ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  obtain ⟨k, hC, hk⟩ : ∃ k : ℝ, C / ν.real Gᶜ < k ∧ 0 < k :=
    ⟨max (C / ν.real Gᶜ) 0 + 1, by linarith [le_max_left (C / ν.real Gᶜ) 0],
      by linarith [le_max_right (C / ν.real Gᶜ) 0]⟩
  let U := fun n : ℕ => interior {x | ∀ i ≥ n, x ∈ S i → k ≤ f i x}
  have cover : Gᶜ ⊆ ⋃ n, U n := by
    refine limit_open_loss Gᶜ S f k ?_
    intro x hx a y ha hy hS hl
    refine hx (graphs x a y ha hy hS ⟨R / Real.exp k, by positivity, ?_⟩)
    intro n
    have hr := pos _ _ (hS n)
    have l : Real.log (R / r (a n) (y n)) < k := lt_of_le_of_lt (le_max_right _ _) (hl n)
    have t := (Real.log_lt_iff_lt_exp (div_pos hR hr)).mp l
    exact (div_le_iff₀ (Real.exp_pos k)).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hr).mp t).le)
  have mono : Monotone U := by
    intro n l hnl
    exact interior_mono fun x hx i hi => hx i (hnl.trans hi)
  have seq : Tendsto (fun n => ν.real (U n)) atTop (𝓝 (ν.real (⋃ n, U n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_iUnion_atTop mono)
  have bound : ν.real (⋃ n, U n) ≤ C / k := by
    apply le_of_tendsto seq
    refine Eventually.of_forall fun n => limit_open_mass μ ν S f C k hk full
      (fun _ => Eventually.of_forall fun _ => le_max_left _ _) fin loss weak (U n)
      isOpen_interior ?_
    filter_upwards [eventually_ge_atTop n] with i hi
    intro x hx
    exact (interior_subset hx.1) i hi hx.2
  have bad := (le_div_iff₀ hk).mp ((measureReal_mono cover).trans bound)
  exact (not_lt.mpr bad) (by rw [mul_comm]; exact (div_lt_iff₀ m).mp hC)
-- END READER limit_log_regular


end RicciFlow.MeanCurvature
