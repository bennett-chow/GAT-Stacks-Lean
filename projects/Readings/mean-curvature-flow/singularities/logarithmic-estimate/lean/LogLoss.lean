/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterating the Gaussian logarithmic loss for mean curvature flow

The declarations below isolate the real analysis and iteration in the book.
The geometric two-scale estimate, the initial patch and convergence of
regular slices against bounded continuous tests are separate inputs.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace RicciFlow.MeanCurvature

-- BEGIN READER logLoss_clip
theorem logLoss_clip (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hab : a ≤ b) :
    max 0 (Real.log (b / d)) ≤ max 0 (Real.log (a / d)) + Real.log (b / a) := by
  rw [Real.log_div ha.ne' hd.ne', Real.log_div hb.ne' hd.ne',
    Real.log_div hb.ne' ha.ne']
  have h := Real.log_le_log ha hab
  apply max_le
  · linarith [le_max_left (0 : ℝ) (Real.log a - Real.log d)]
  · linarith [le_max_right (0 : ℝ) (Real.log a - Real.log d)]
-- END READER logLoss_clip

-- BEGIN READER logLoss_mixture
theorem logLoss_mixture (x y z η c : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hx : |x - z| ≤ c) (hy : |y - z| ≤ c) : |(1 - η) * x + η * y - z| ≤ c := by
  rw [show (1 - η) * x + η * y - z = (1 - η) * (x - z) + η * (y - z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hη'), abs_of_nonneg hη]
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hη'), mul_le_mul_of_nonneg_left hy hη]
-- END READER logLoss_mixture

-- BEGIN READER logLoss_square
theorem logLoss_square (x y z s t : ℝ) (hs : 0 < s) (ht : s < t) :
    (x - z) ^ 2 / s + (z - y) ^ 2 / (t - s) =
    (x - y) ^ 2 / t + t / (s * (t - s)) *
      (z - ((t - s) * x + s * y) / t) ^ 2 := by
  have hp := sub_pos.mpr ht
  have ht' := hs.trans ht
  field_simp
  ring
-- END READER logLoss_square

-- BEGIN READER logLoss_average
theorem logLoss_average {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k F : X → ℝ) (M : ℝ) (hk : Integrable k μ) (hn : ∀ᵐ z ∂μ, 0 ≤ k z)
    (mass : ∫ z, k z ∂μ = 1) (hi : Integrable (fun z => k z * F z) μ)
    (bound : ∀ᵐ z ∂μ, F z ≤ M) : ∫ z, k z * F z ∂μ ≤ M := by
  have step : ∀ᵐ z ∂μ, k z * F z ≤ k z * M := by
    filter_upwards [hn, bound] with z hz hb using mul_le_mul_of_nonneg_left hb hz
  have h := integral_mono_ae hi (hk.mul_const M) step
  rwa [integral_mul_const, mass, one_mul] at h
-- END READER logLoss_average

/-- On a logarithmic lag axis a step of size d advances each reading by d.
Testing the proposed estimate on the identity gives a necessary length bound. -/
-- BEGIN READER logLoss_samples
theorem logLoss_samples (N : ℕ) (a : ℕ → ℝ) (L d : ℝ)
    (covers : ∀ g : ℝ → ℝ, Monotone g →
      g (L + d) - g 0 ≤ ∑ j ∈ Finset.range N, (g (a j + d) - g (a j))) :
    L + d ≤ (N : ℝ) * d := by
  simpa using covers id monotone_id
-- END READER logLoss_samples

/-- Fixed reading positions work for every step at least as large as b.
A shorter last spacing avoids looking beyond L + d. -/
-- BEGIN READER logLoss_readings
theorem logLoss_readings (n : ℕ) (b L d : ℝ) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (span : L ≤ (n : ℝ) * b) (step : b ≤ d) (g : ℝ → ℝ) (mono : Monotone g) :
    let a (j : ℕ) := min L ((j : ℝ) * b)
    g (L + d) - g 0 ≤ ∑ j ∈ Finset.range (n + 1), (g (a j + d) - g (a j)) := by
  intro a
  have next (j : ℕ) : a (j + 1) ≤ a j + d := by
    dsimp only [a]
    rw [← min_add_add_right, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (hb.trans step))
    · exact (min_le_right _ _).trans (by linarith only [step])
  have first : a 0 = 0 := by simp [a, hL]
  have last : a n = L := min_eq_left span
  have run (k : ℕ) :
      g (a k + d) - g 0 ≤ ∑ j ∈ Finset.range (k + 1), (g (a j + d) - g (a j)) := by
    induction k with
    | zero => simp [first]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, mono (next k)]
  simpa only [last] using run n
-- END READER logLoss_readings

-- BEGIN READER logLoss_tail
theorem logLoss_tail (d R t : ℝ) (ht : 0 < t) (far : R ^ 2 * t ≤ d ^ 2) :
    Real.exp (-(d ^ 2) / (4 * t)) / t ≤
      2 * Real.exp (-(R ^ 2) / 8) * (Real.exp (-(d ^ 2) / (8 * t)) / (2 * t)) := by
  have h : -(d ^ 2) / (4 * t) ≤ -(R ^ 2) / 8 + -(d ^ 2) / (8 * t) := by
    field_simp
    linarith
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at h'
  calc
    _ ≤ Real.exp (-(R ^ 2) / 8) * Real.exp (-(d ^ 2) / (8 * t)) / t :=
      div_le_div_of_nonneg_right h' ht.le
    _ = _ := by ring
-- END READER logLoss_tail

-- BEGIN READER logLoss_step
theorem logLoss_step {X : Type*} [Nonempty X] (P Q : X → ℝ) (B : ℝ)
    (hp : BddAbove (Set.range P)) (hq : BddAbove (Set.range Q))
    (cases : ∀ x, P x ≤ Q x ∨ ∀ M, (∀ y, P y ≤ M) → P x ≤ B + M / 2) :
    (⨆ x, P x) ≤ max (⨆ x, Q x) (2 * B) := by
  have h : (⨆ x, P x) ≤ max (⨆ x, Q x) (B + (⨆ y, P y) / 2) := by
    refine ciSup_le fun x => ?_
    rcases cases x with h | h
    · exact (h.trans (le_ciSup hq x)).trans (le_max_left _ _)
    · exact (h _ (le_ciSup hp)).trans (le_max_right _ _)
  rcases le_max_iff.mp h with h | h
  · exact h.trans (le_max_left _ _)
  · exact le_max_of_le_right (by linarith)
-- END READER logLoss_step

-- BEGIN READER logLoss_sign
theorem logLoss_sign (m n c d : ℝ) (h : n ≤ c * m + d) (hm : 0 ≤ m)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (c + d) * (-m - 1) ≤ -n := by
  nlinarith
-- END READER logLoss_sign

-- BEGIN READER logLoss_chain
theorem logLoss_chain (F : ℝ → ℝ) (good : ℝ → Prop) (u a B : ℝ) (ha : 0 < a)
    (step : ∀ t, a ≤ t → 10 * t < u → good t →
      ∃ s, 2 * t ≤ s ∧ s < 3 * t ∧ good s ∧ F t ≤ max B (F s))
    (finish : ∀ s, a ≤ s → 10 * s ≥ u → 2 * s ≤ u → good s → F s ≤ B)
    (t : ℝ) (lo : a ≤ t) (hi : 2 * t ≤ u) (ht : good t) : F t ≤ B := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u / a) (by norm_num : (1 : ℝ) < 2)
  have h : u ≤ 10 * t * 2 ^ n := by
    have h' := (div_lt_iff₀ ha).mp hn
    nlinarith [mul_le_mul_of_nonneg_right lo (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  clear hn
  induction n generalizing t with
  | zero =>
    rw [pow_zero, mul_one] at h
    exact finish t lo h hi ht
  | succ n ih =>
    by_cases stop : u ≤ 10 * t
    · exact finish t lo stop hi ht
    obtain ⟨s, hs, hs', hgood, bound⟩ := step t lo (lt_of_not_ge stop) ht
    have hnext : u ≤ 10 * s * 2 ^ n := by
      rw [pow_succ] at h
      nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 2 ^ n)]
    exact bound.trans (max_le le_rfl (ih s (by linarith) (by linarith) hgood hnext))
-- END READER logLoss_chain

-- BEGIN READER logLoss_iteration
theorem logLoss_iteration (F : ℝ → ℝ → ℝ) (good : ℝ → Prop) (h T a K D : ℝ)
    (ha : 0 < a) (floorBound : 30 * a ≤ h) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (initial : ∀ u t, u ≤ T → u ≤ h → a ≤ t → 2 * t ≤ u → good (u - t) → F u t ≤ K)
    (step : ∀ u t, u ≤ T → a ≤ t → 10 * t < u → good (u - t) →
      ∃ s, 2 * t ≤ s ∧ s < 3 * t ∧ good (u - s) ∧ F u t ≤ max K (F u s))
    (shift : ∀ u t, u ≤ T → h < u → u ≤ 10 * t → 2 * t ≤ u → good (u - t) →
      F u t ≤ 2 * F (u - t + t / 3) (t / 3) + D)
    (n : ℕ) (u t : ℝ) (hu : u ≤ T) (reach : u ≤ (21 / 20 : ℝ) ^ n * h)
    (lo : a ≤ t) (hi : 2 * t ≤ u) (ht : good (u - t)) :
    F u t ≤ 2 ^ n * (K + D) - D := by
  induction n generalizing u t with
  | zero =>
    simp only [pow_zero, one_mul] at reach ⊢
    linarith [initial u t hu reach lo hi ht]
  | succ n ih =>
    have kb : K ≤ 2 ^ (n + 1) * (K + D) - D := by
      have p : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right p (add_nonneg hk hd)]
    by_cases base : u ≤ h
    · exact (initial u t hu base lo hi ht).trans kb
    refine logLoss_chain (F u) (fun s => good (u - s)) u a _ ha ?_ ?_ t lo hi ht
    · intro r hr small gr
      obtain ⟨s, a₁, a₂, a₃, p⟩ := step u r hu hr small gr
      exact ⟨s, a₁, a₂, a₃, p.trans (max_le_max kb le_rfl)⟩
    · intro r _ large top gr
      have next : u - r + r / 3 ≤ (21 / 20 : ℝ) ^ n * h := by
        rw [pow_succ] at reach
        linarith
      have g : good (u - r + r / 3 - r / 3) := by rwa [add_sub_cancel_right]
      have p := ih (u - r + r / 3) (r / 3) (by linarith) next (by linarith) (by linarith) g
      rw [pow_succ]
      linarith [shift u r hu (lt_of_not_ge base) large top gr]
-- END READER logLoss_iteration

-- BEGIN READER logLoss_horizon
theorem logLoss_horizon (h T : ℝ) (hh : 0 < h) :
    ∃ n : ℕ, ∀ u ≤ T, u ≤ (21 / 20 : ℝ) ^ n * h := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / h) (by norm_num : (1 : ℝ) < 21 / 20)
  exact ⟨n, fun _ hu => hu.trans ((div_lt_iff₀ hh).mp hn).le⟩
-- END READER logLoss_horizon

-- BEGIN READER logLoss_chord
theorem logLoss_chord (s d κ : ℝ) (small : κ * s ≤ 1 / 10) (length : 0 ≤ s)
    (project : s - κ * s ^ 2 / 2 ≤ d) : s ≤ 2 * d := by
  linarith [mul_le_mul_of_nonneg_right small length]
-- END READER logLoss_chord

-- BEGIN READER logLoss_projection
theorem logLoss_projection (s d p κ : ℝ) (length : 0 ≤ s) (chord : 0 < d)
    (small : κ * s ≤ 1 / 10)
    (angle : 9 / 10 * s - κ * s ^ 2 / 2 ≤ p) (nontrivial : d ≤ s) : 0 < p := by
  nlinarith [mul_le_mul_of_nonneg_right small length]
-- END READER logLoss_projection

-- BEGIN READER logLoss_slice
theorem logLoss_slice (I J : ℕ → ℝ) (m C : ℝ) (weak : Tendsto I atTop (𝓝 m))
    (error : Tendsto (fun n => J n - I n) atTop (𝓝 0)) (h : ∀ᶠ n in atTop, J n ≤ C) :
    m ≤ C := by
  have hj : Tendsto J atTop (𝓝 m) := by
    simpa using error.add weak
  exact le_of_tendsto hj h
-- END READER logLoss_slice

-- BEGIN READER logLoss_unclip
theorem logLoss_unclip {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ) (C : ℝ) (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] f n) (hm : Monotone f)
    (bound : ∀ n, ∫ x, f n x ∂μ ≤ C) :
    (∫⁻ x, ⨆ n, ENNReal.ofReal (f n x) ∂μ) ≤ ENNReal.ofReal C := by
  have mono : Monotone (fun n x => ENNReal.ofReal (f n x)) :=
    fun _ _ hab x => ENNReal.ofReal_le_ofReal (hm hab x)
  rw [lintegral_iSup' (fun n => (hi n).aemeasurable.ennreal_ofReal)
    (ae_of_all μ fun x _ _ h => mono h x)]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
  exact ENNReal.ofReal_le_ofReal (bound n)
-- END READER logLoss_unclip

-- BEGIN READER logLoss_infimum
theorem logLoss_infimum {X : Type*} [MetricSpace X] (f : X → ℝ)
    (hf : ∀ x, 0 < f x) (x : X) (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (h : ∀ y, dist x y < r → c ≤ f y) :
    0 < (⨅ y, dist x y + f y) ∧ (⨅ y, dist x y + f y) ≤ f x := by
  let : Nonempty X := ⟨x⟩
  have lower : ∀ y, min r c ≤ dist x y + f y := by
    intro y
    rcases lt_or_ge (dist x y) r with hy | hy
    · exact (min_le_right _ _).trans ((h y hy).trans (le_add_of_nonneg_left dist_nonneg))
    · exact (min_le_left _ _).trans (hy.trans (le_add_of_nonneg_right (hf y).le))
  refine ⟨lt_of_lt_of_le (lt_min hr hc) (le_ciInf lower), ?_⟩
  have hb : BddBelow (Set.range fun y => dist x y + f y) :=
    ⟨min r c, by rintro _ ⟨y, rfl⟩; exact lower y⟩
  simpa using ciInf_le hb x
-- END READER logLoss_infimum

-- BEGIN READER logLoss_majorant
theorem logLoss_majorant {X : Type*} [MetricSpace X] (L : X → ℝ)
    (hn : ∀ x, 0 ≤ L x) (localBound : ∀ x, ∃ r > 0, ∃ B, ∀ y, dist x y < r → L y ≤ B) :
    ∃ C : X → ℝ, Continuous C ∧ ∀ x, L x < C x := by
  let f : X → ℝ := fun x => 1 / (1 + L x)
  let g : X → ℝ := fun x => ⨅ y, dist x y + f y
  have pos : ∀ x, 0 < 1 + L x := fun x => by linarith [hn x]
  have hf : ∀ x, 0 < f x := fun x => one_div_pos.mpr (pos x)
  have bounds : ∀ x, 0 < g x ∧ g x ≤ f x := by
    intro x
    obtain ⟨r, hr, B, hb⟩ := localBound x
    have positive : 0 < 1 + B := by linarith [pos x, hb x (by simpa using hr)]
    exact logLoss_infimum f hf x r _ hr (one_div_pos.mpr positive)
      (fun y hy => one_div_le_one_div_of_le (pos y) (by linarith [hb y hy]))
  have triangle : ∀ x y, g x - g y ≤ dist x y := by
    intro x y
    let : Nonempty X := ⟨x⟩
    have hb : BddBelow (Set.range fun z => dist x z + f z) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact add_nonneg dist_nonneg (hf z).le
    have h : g x - dist x y ≤ g y := by
      refine le_ciInf fun z => ?_
      have hle : g x ≤ dist x z + f z := ciInf_le hb z
      linarith [dist_triangle x y z]
    linarith
  have lip : LipschitzWith 1 g := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    exact ⟨by linarith [triangle y x, dist_comm y x], triangle x y⟩
  refine ⟨fun x => (g x)⁻¹, lip.continuous.inv₀ (fun x => (bounds x).1.ne'), fun x => ?_⟩
  have h := one_div_le_one_div_of_le (bounds x).1 (bounds x).2
  simp only [f, one_div, inv_inv] at h
  linarith
-- END READER logLoss_majorant

end RicciFlow.MeanCurvature
