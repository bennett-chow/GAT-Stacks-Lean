/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scale on an interval of generic singularities

The geometric part of the canonical neighborhood argument supplies the
subsequential hypothesis of generic_cost. The other hypotheses of the
application, including Brakke evolution and complement topology, are
explained in the accompanying text.
-/

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace RicciFlow.MeanCurvature


-- BEGIN READER generic_window
theorem generic_window (s t T r L : ℝ)
    (early : r ^ 2 * L < t) (late : r ^ 2 * L < T - t)
    (time : |s| ≤ L) : 0 < t + r ^ 2 * s ∧ t + r ^ 2 * s < T := by
  obtain ⟨l, u⟩ := abs_le.mp time
  constructor
  · linarith [mul_le_mul_of_nonneg_left l (sq_nonneg r)]
  · linarith [mul_le_mul_of_nonneg_left u (sq_nonneg r)]
-- END READER generic_window

-- BEGIN READER generic_entropy
theorem generic_entropy (small : ℕ → ℝ) (large : ℕ → ℕ → ℝ)
    (fixed : ℕ → ℝ) (v d : ℝ) (hs : Tendsto small atTop (𝓝 v))
    (compare : ∀ j, ∀ᶠ i in atTop, small i ≤ large j i)
    (pass : ∀ j, Tendsto (large j) atTop (𝓝 (fixed j)))
    (density : Tendsto fixed atTop (𝓝 d)) : v ≤ d := by
  exact ge_of_tendsto density (Eventually.of_forall fun j =>
    le_of_tendsto_of_tendsto hs (pass j) (compare j))
-- END READER generic_entropy

-- BEGIN READER generic_mark
theorem generic_mark (r H : ℝ) (hr : 0 < r) :
    |H / r⁻¹| = r * |H| := by
  rw [div_inv_eq_mul, abs_mul, abs_of_pos hr, mul_comm]
-- END READER generic_mark

-- BEGIN READER generic_normalize
theorem generic_normalize {S : Set ℝ} {r : ℝ} (hr : 0 < r) (sup : IsLUB S r) :
    IsLUB ((fun s => s / r) '' S) 1 := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact (div_le_iff₀ hr).mpr (by simpa using sup.1 hs)
  · intro u hu
    have h : r ≤ u * r := sup.2 (fun s hs =>
      (div_le_iff₀ hr).mp (hu (mem_image_of_mem _ hs)))
    exact (mul_le_mul_iff_left₀ hr).mp (by simpa using h)
-- END READER generic_normalize

-- BEGIN READER generic_chord
theorem generic_chord (a b h k m d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1)
    (bound : |m + (a * h + b * k)| ≤ 2)
    (error : |m - (a * h + b * k)| ≤ a * b * d / 4) :
    m ^ 2 ≤ a * h ^ 2 + b * k ^ 2 + a * b * d / 2 := by
  have e := mul_le_mul error bound (abs_nonneg _) ((abs_nonneg _).trans error)
  rw [← abs_mul] at e
  have j : (a * h + b * k) ^ 2 ≤ a * h ^ 2 + b * k ^ 2 := by
    have id : a * h ^ 2 + b * k ^ 2 - (a * h + b * k) ^ 2 =
        a * b * (h - k) ^ 2 := by
      rw [show b = 1 - a by linarith]
      ring
    exact sub_nonneg.mp (id.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg (h - k)))
  linarith [(le_abs_self _).trans e]
-- END READER generic_chord

-- BEGIN READER generic_disk
theorem generic_disk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} (base : Convex ℝ U) (f : E → ℝ) (R : ℝ)
    (chord : ∀ x ∈ U, ∀ y ∈ U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ^ 2 ≤ a * f x ^ 2 + b * f y ^ 2 + a * b * ‖x - y‖ ^ 2 / 2) :
    Convex ℝ {x ∈ U | ‖x‖ ^ 2 + f x ^ 2 < R ^ 2} := by
  rintro x ⟨hx, sx⟩ y ⟨hy, sy⟩ a b ha hb hab
  refine ⟨base hx hy ha hb hab, ?_⟩
  have id : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show b = 1 - a by linarith]
    ring
  have e : a * (‖x‖ ^ 2 + f x ^ 2) + b * (‖y‖ ^ 2 + f y ^ 2) < R ^ 2 := by
    calc
      _ ≤ (a + b) * max (‖x‖ ^ 2 + f x ^ 2) (‖y‖ ^ 2 + f y ^ 2) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ < _ := by rw [hab, one_mul]; exact max_lt sx sy
  rw [id]
  linarith [chord x hx y hy a b ha hb hab, mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]
-- END READER generic_disk

-- BEGIN READER generic_larger
theorem generic_larger {S : Set ℝ} (scale : IsLUB S 1) (larger : 2 ∈ S) : False := by
  have h : (2 : ℝ) ≤ 1 := scale.1 larger
  linarith
-- END READER generic_larger


-- BEGIN READER generic_threshold
theorem generic_threshold (k R r : ℝ) (remaining : 0 < R ^ 2 - 2 * k * r ^ 2) :
    (10000 * r ^ 2 * (k / (R ^ 2 - 2 * k * r ^ 2)) ≤ 1) ↔
    10002 * k * r ^ 2 ≤ R ^ 2 := by
  rw [← mul_div_assoc, div_le_iff₀ remaining]
  constructor <;> intro h <;> linarith
-- END READER generic_threshold

-- BEGIN READER generic_round
theorem generic_round (k R r : ℝ) (hR : 0 < R) (hr : 0 < r)
    (edge : 10002 * k * r ^ 2 = R ^ 2) :
    r⁻¹ ^ 2 = (10002 / k) * (k / R) ^ 2 := by
  field_simp
  nlinarith [congrArg (fun a : ℝ => k * a) edge]
-- END READER generic_round

-- BEGIN READER generic_gap
theorem generic_gap {X : Type*} (r H : X → ℝ) (positive : ∀ x, 0 < r x)
    (nonneg : ∀ x, 0 ≤ H x)
    (models : ∀ p : ℕ → X, Tendsto (fun n => r (p n)) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ, 0 < h ∧
        Tendsto (fun n => r (p (φ n)) * H (p (φ n))) atTop (𝓝 h)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x < c → c ≤ r x * H x := by
  by_contra hn
  push Not at hn
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ep : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p small tiny using fun n => hn (e n) (ep n)
  have a : Tendsto (fun n => r (p n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (positive _).le) (fun n => (small n).le) lim
  have b : Tendsto (fun n => r (p n) * H (p n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (positive _).le (nonneg _)) (fun n => (tiny n).le) lim
  obtain ⟨φ, mono, h, pos, conv⟩ := models p a
  exact pos.ne (tendsto_nhds_unique (b.comp mono.tendsto_atTop) conv)
-- END READER generic_gap

-- BEGIN READER generic_split
theorem generic_split (r H c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (gap : r < c → c ≤ r * H) :
    r⁻¹ ^ 2 ≤ c⁻¹ ^ 2 * (H ^ 2 + 1) := by
  by_cases h : r < c
  · have le : r⁻¹ ≤ c⁻¹ * H := by
      field_simp
      nlinarith [gap h]
    calc
      _ ≤ (c⁻¹ * H) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hr.le) le _
      _ ≤ _ := by rw [mul_pow]; nlinarith [sq_nonneg c⁻¹]
  · have le := one_div_le_one_div_of_le hc (le_of_not_gt h)
    rw [one_div, one_div] at le
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) le 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith [sq_nonneg H]))
-- END READER generic_split

-- BEGIN READER generic_cost
theorem generic_cost {X : Type*} (r H : X → ℝ) (positive : ∀ x, 0 < r x)
    (nonneg : ∀ x, 0 ≤ H x)
    (models : ∀ p : ℕ → X, Tendsto (fun n => r (p n)) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ, 0 < h ∧
        Tendsto (fun n => r (p (φ n)) * H (p (φ n))) atTop (𝓝 h)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, (r x)⁻¹ ^ 2 ≤ C * ((H x) ^ 2 + 1) := by
  obtain ⟨c, hc, gap⟩ := generic_gap r H positive nonneg models
  exact ⟨c⁻¹ ^ 2, by positivity, fun x => generic_split _ _ _ (positive x) hc (gap x)⟩
-- END READER generic_cost

-- BEGIN READER generic_integral
theorem generic_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r H : X → ℝ) (C : ℝ) (meas : AEStronglyMeasurable (fun x => (r x)⁻¹ ^ 2) μ)
    (energy : Integrable (fun x => H x ^ 2) μ) (mass : Integrable (fun _ => (1 : ℝ)) μ)
    (cost : ∀ᵐ x ∂μ, (r x)⁻¹ ^ 2 ≤ C * (H x ^ 2 + 1)) :
    Integrable (fun x => (r x)⁻¹ ^ 2) μ ∧
    (∫ x, (r x)⁻¹ ^ 2 ∂μ) ≤ C * ((∫ x, H x ^ 2 ∂μ) + ∫ _x, (1 : ℝ) ∂μ) := by
  have major := (energy.add mass).const_mul C
  have fine : Integrable (fun x => (r x)⁻¹ ^ 2) μ := by
    apply major.mono' meas
    filter_upwards [cost] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨fine, ?_⟩
  rw [← integral_add energy mass, ← integral_const_mul]
  exact integral_mono_ae fine major cost
-- END READER generic_integral

-- BEGIN READER generic_area
theorem generic_area (I C E A M N d : ℝ) (hc : 0 ≤ C) (hn : 0 ≤ N)
    (brakke : N + E ≤ M) (mass : A ≤ d * M) (point : I ≤ C * (E + A)) :
    I ≤ C * (1 + d) * M := by
  rw [mul_assoc]
  exact point.trans (mul_le_mul_of_nonneg_left (by linarith) hc)
-- END READER generic_area

-- BEGIN READER generic_genus
theorem generic_genus {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (early : U →ₗ[ℚ] W) (late : V →ₗ[ℚ] W)
    (onto : Function.Surjective early) (inj : Function.Injective late)
    (g h : ℕ) (first : Module.finrank ℚ U = 2 * g) (last : Module.finrank ℚ V = 2 * h) :
    h ≤ g := by
  let := Module.Finite.of_surjective early onto
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have b := LinearMap.finrank_le_finrank_of_surjective onto
  omega
-- END READER generic_genus

/-- The error between two points on a curve parametrized by its positive level.
The gradient inequality gives the speed hypothesis in the application. -/
-- BEGIN READER generic_travel
theorem generic_travel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g v : ℝ → E) (a b C θ : ℝ) (ha : 0 < a) (hab : a ≤ b) (hθ : θ < 1)
    (hg : ContinuousOn g (Icc a b))
    (hv : ∀ s ∈ Ico a b, HasDerivWithinAt g (v s) (Ici s) s)
    (speed : ∀ s ∈ Ico a b, ‖v s‖ ≤ C * s ^ (-θ)) :
    ‖g b - g a‖ ≤ C / (1 - θ) * (b ^ (1 - θ) - a ^ (1 - θ)) := by
  let B := fun s : ℝ => C / (1 - θ) * (s ^ (1 - θ) - a ^ (1 - θ))
  have dB : ∀ s ∈ Icc a b, HasDerivAt B (C * s ^ (-θ)) s := by
    intro s hs
    have d := Real.hasDerivAt_rpow_const (p := 1 - θ)
      (Or.inl (ha.trans_le hs.1).ne')
    have h := (d.sub_const (a ^ (1 - θ))).const_mul (C / (1 - θ))
    rw [show 1 - θ - 1 = -θ by ring, ← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hθ).ne'] at h
    exact h
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => g s - g a) (f' := v) (B := B) (B' := fun s => C * s ^ (-θ))
    (hg.sub continuousOn_const) _ _ _ _ speed (right_mem_Icc.mpr hab)
  · exact fun s hs => (hv s hs).sub_const (g a)
  · simp [B]
  · exact fun s hs => (dB s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (dB s (Ico_subset_Icc_self hs)).hasDerivWithinAt
-- END READER generic_travel

/-- If paths joining two points stay in arbitrarily thin bands, every
intermediate compact sphere meets the zero level. -/
-- BEGIN READER generic_band
theorem generic_band {X : Type*} [MetricSpace X] (p q : X) (r : ℝ)
    (hr : 0 < r) (sep : r < dist p q) (compact : IsCompact (Metric.sphere q r))
    (f : X → ℝ) (hf : ContinuousOn f (Metric.sphere q r))
    (paths : ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → X, ContinuousOn g (Icc 0 1) ∧
      g 0 = q ∧ g 1 = p ∧ ∀ t ∈ Icc 0 1, |f (g t)| ≤ ε) :
    ∃ x ∈ Metric.sphere q r, f x = 0 := by
  by_contra! miss
  obtain ⟨δ, hδ, lower⟩ := compact.exists_forall_le' hf.abs
    (fun x hx => abs_pos.mpr (miss x hx))
  obtain ⟨g, hg, hq, hp, small⟩ := paths (δ / 2) (by positivity)
  have hrange : r ∈ Icc (dist (g 0) q) (dist (g 1) q) := by
    rw [hq, hp, dist_self]
    exact ⟨hr.le, sep.le⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    ((continuous_id.dist (continuous_const (y := q))).comp_continuousOn hg) hrange
  have inside : g t ∈ Metric.sphere q r := he
  linarith [lower _ inside, small t ht]
-- END READER generic_band

-- BEGIN READER generic_first
theorem generic_first {X : Type*} [TopologicalSpace X]
    {S : Set X} (compact : IsCompact S) (nonempty : S.Nonempty)
    (time : X → ℝ) (cont : Continuous time) :
    ∃ p ∈ S, ∀ q ∈ S, time p ≤ time q := by
  exact compact.exists_isMinOn nonempty cont.continuousOn
-- END READER generic_first


/-- Compare normalized squared distances on the support of a fixed multiple
of the earlier Gaussian length. The origin has distance a and the displaced
center has distance b. The number d is the ratio of the two lags. -/
-- BEGIN READER generic_squareError
theorem generic_squareError (a b d R e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ R) (hB : b ≤ R) (he : 0 ≤ e) (shift : a - b ≤ e)
    (rate : 1 - d ≤ e) :
    a ^ 2 - d * b ^ 2 ≤ e * (2 * R + R ^ 2) := by
  calc
    _ = (a - b) * (a + b) + (1 - d) * b ^ 2 := by ring
    _ ≤ e * (2 * R) + e * R ^ 2 := by
      exact add_le_add
        (mul_le_mul shift (by linarith) (add_nonneg ha hb) he)
        (mul_le_mul rate (pow_le_pow_left₀ hb hB 2) (sq_nonneg b) he)
    _ = _ := by ring
-- END READER generic_squareError

/-- Include the normalization and the spatial cutoff in the Gaussian comparison. -/
-- BEGIN READER generic_weight
theorem generic_weight (a b d w D W E : ℝ) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (ratio : d ≤ D) (cutoff : w ≤ W) (error : a ^ 2 - d * b ^ 2 ≤ E) :
    d * w * Real.exp (-(d * b ^ 2)) ≤
      D * W * Real.exp E * Real.exp (-(a ^ 2)) := by
  rw [mul_assoc (D * W), ← Real.exp_add]
  exact mul_le_mul (mul_le_mul ratio cutoff hw (hd.trans ratio))
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    (mul_nonneg (hd.trans ratio) (hw.trans cutoff))
-- END READER generic_weight

/-- A common window and threshold from the compactness conclusion for
sequences satisfying successively larger tests. -/
-- BEGIN READER generic_finite
theorem generic_finite {X : Type*} (test : ℕ → X → Prop) (h : X → ℝ)
    (nonneg : ∀ x, 0 ≤ h x)
    (models : ∀ p : ℕ → X, (∀ n, test n (p n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : ℝ, 0 < b ∧
        Tendsto (fun n => h (p (φ n))) atTop (𝓝 b)) :
    ∃ n : ℕ, ∀ x, test n x → 1 / ((n : ℝ) + 1) ≤ h x := by
  by_contra hn
  push Not at hn
  choose p passes small using hn
  obtain ⟨φ, mono, b, hb, conv⟩ := models p passes
  have zero : Tendsto (fun n => h (p n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => nonneg _) (fun n => (small n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact hb.ne' (tendsto_nhds_unique conv (zero.comp mono.tendsto_atTop))
-- END READER generic_finite

/-- If the finite test applies whenever the observed radius contains the
required multiple of the local scale, the other case costs the inverse
observed radius. -/
-- BEGIN READER generic_scaleBound
theorem generic_scaleBound (r H R L c : ℝ) (hr : 0 < r) (hR : 0 < R)
    (hc : 0 < c) (gap : L * r ≤ R → c ≤ r * H) :
    (1 / r) ^ 2 ≤ (H / c) ^ 2 + (L / R) ^ 2 := by
  by_cases fit : L * r ≤ R
  · have key : 1 / r ≤ H / c := by
      rw [div_le_div_iff₀ hr hc]
      linarith [gap fit]
    exact (pow_le_pow_left₀ (by positivity) key 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · have key : 1 / r ≤ L / R := by
      rw [div_le_div_iff₀ hr hR]
      linarith
    exact (pow_le_pow_left₀ (by positivity) key 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))
-- END READER generic_scaleBound


end RicciFlow.MeanCurvature
