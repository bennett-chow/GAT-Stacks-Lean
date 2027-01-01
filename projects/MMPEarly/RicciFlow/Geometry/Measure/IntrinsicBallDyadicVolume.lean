/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Measure.LocalIntrinsicBallVolume
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Dyadic physical ball volumes

Local smooth volume controls the final factor in a dyadic iteration. The one-step
Sobolev recurrence remains an explicit hypothesis for the uniform lower bound.
-/
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure

private lemma affine_mul_pow_tendsto {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (A B : ℝ) :
    Tendsto (fun k : ℕ => (A + B * k) * θ ^ k) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).const_mul A
  have h₂ := (tendsto_self_mul_const_pow_of_lt_one hθ hθ1).const_mul B
  convert h₁.add h₂ using 1
  · ext k; ring
  · simp

private lemma lower_of_log_recurrence {a : ℕ → ℝ} {θ D B : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hlim : Tendsto (fun k => a k * θ ^ k) atTop (𝓝 0))
    (hstep : ∀ k, θ * a (k + 1) ≤ a k + D + B * k) :
    -(D / (1 - θ) + B * θ / (1 - θ) ^ 2) ≤ a 0 := by
  let E := D / (1 - θ) + B * θ / (1 - θ) ^ 2
  let F := B / (1 - θ)
  have hne : 1 - θ ≠ 0 := ne_of_gt (sub_pos.mpr hθ1)
  have hid (k : ℕ) : θ * (E + F * (k + 1)) + D + B * k = E + F * k := by
    dsimp [E, F]
    field_simp
    ring
  have hstep' (k : ℕ) : θ * (a (k + 1) + E + F * (k + 1)) ≤ a k + E + F * k := by
    nlinarith [hstep k, hid k]
  have hiter (k : ℕ) : θ ^ k * (a k + E + F * k) ≤ a 0 + E := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left (hstep' k) (pow_nonneg hθ k)
      calc
        θ ^ (k + 1) * (a (k + 1) + E + F * (k + 1 : ℕ)) =
            θ ^ k * (θ * (a (k + 1) + E + F * (k + 1))) := by
              push_cast
              ring
        _ ≤ θ ^ k * (a k + E + F * k) := h
        _ ≤ a 0 + E := ih
  have ht : Tendsto (fun k : ℕ => θ ^ k * (a k + E + F * k)) atTop (𝓝 0) := by
    convert hlim.add (affine_mul_pow_tendsto hθ hθ1 E F) using 1
    · ext k; ring
    · simp
  have h := le_of_tendsto ht (Eventually.of_forall hiter)
  dsimp [E] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private lemma physical_ball_pos (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hr : 0 < r) :
    0 < riemannianVolumeMeasure I M g {z | riemannianEDistOf g p z < ENNReal.ofReal r} := by
  obtain ⟨c, r₀, hc, hr₀, _, h⟩ := exists_pos_local_intrinsic_ball_volume_lower g p
  have hs : 0 < min r r₀ := lt_min hr hr₀
  refine (ENNReal.ofReal_pos.mpr (mul_pos hc (pow_pos hs (Module.finrank ℝ E)))).trans_le ?_
  refine (h _ hs (min_le_right _ _)).trans (measure_mono ?_)
  intro z hz
  exact hz.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))

private lemma physical_ball_log_mul_pow_tendsto (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)] (p : M) {r θ : ℝ}
    (hr : 0 < r) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun k : ℕ =>
      Real.log ((riemannianVolumeMeasure I M g)
        {z | riemannianEDistOf g p z < ENNReal.ofReal (r / (2 : ℝ) ^ k)}).toReal * θ ^ k)
      atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let V : ℝ → ℝ := fun s => (μ {z | riemannianEDistOf g p z < ENNReal.ofReal s}).toReal
  have hV (s : ℝ) (hs : 0 < s) : 0 < V s :=
    ENNReal.toReal_pos (physical_ball_pos g p hs).ne' (measure_ne_top _ _)
  obtain ⟨c, r₀, hc, hr₀, _, hlower⟩ := exists_pos_local_intrinsic_ball_volume_lower g p
  have hsmall : ∀ᶠ k : ℕ in atTop, r / (2 : ℝ) ^ k ≤ r₀ :=
    ((tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).eventually
      (gt_mem_nhds hr₀)).mono (fun _ h => h.le)
  have low : ∀ᶠ k : ℕ in atTop,
      (Real.log c + (Module.finrank ℝ E : ℝ) * Real.log r +
        (-(Module.finrank ℝ E : ℝ) * Real.log 2) * k) * θ ^ k ≤
        Real.log (V (r / (2 : ℝ) ^ k)) * θ ^ k := by
    filter_upwards [hsmall] with k hk
    have hrad : 0 < r / (2 : ℝ) ^ k := div_pos hr (pow_pos (by norm_num) _)
    have hreal : c * (r / (2 : ℝ) ^ k) ^ Module.finrank ℝ E ≤ V (r / (2 : ℝ) ^ k) :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hlower _ hrad hk)
    have hlog := Real.log_le_log (mul_pos hc (pow_pos hrad _)) hreal
    rw [Real.log_mul hc.ne' (pow_pos hrad _).ne', Real.log_pow,
      Real.log_div hr.ne' (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne', Real.log_pow] at hlog
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hθ k)
    convert hlog using 1; ring
  have high : ∀ᶠ k : ℕ in atTop,
      Real.log (V (r / (2 : ℝ) ^ k)) * θ ^ k ≤ Real.log (μ univ).toReal * θ ^ k := by
    exact .of_forall fun k => mul_le_mul_of_nonneg_right
      (Real.log_le_log (hV _ (div_pos hr (pow_pos (by norm_num) _)))
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))))
      (pow_nonneg hθ k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (affine_mul_pow_tendsto hθ hθ1 _ _)
    (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).const_mul
        (Real.log (μ univ).toReal))
    low high

/-- The actual physical dyadic-volume factor tends to one, using the produced local
smooth volume bound and finite total physical volume. -/
theorem tendsto_intrinsic_ball_volume_dyadic_rpow (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)] (p : M) {r q : ℝ}
    (hr : 0 < r) (hq : 1 < q) :
    Tendsto (fun k : ℕ => Real.rpow
      ((riemannianVolumeMeasure I M g)
        {z | riemannianEDistOf g p z < ENNReal.ofReal (r / (2 : ℝ) ^ k)}).toReal
      ((1 / q) ^ k)) atTop (𝓝 1) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hθ : 0 ≤ 1 / q := le_of_lt (one_div_pos.mpr hq0)
  have hθ1 : 1 / q < 1 := (div_lt_one hq0).mpr hq
  have h := (Real.continuous_exp.tendsto 0).comp
    (physical_ball_log_mul_pow_tendsto g p hr hθ hθ1)
  simpa only [Real.exp_zero] using h.congr' (Eventually.of_forall fun k => by
    change Real.exp _ = _
    symm
    apply Real.rpow_def_of_pos
    exact ENNReal.toReal_pos
      (physical_ball_pos g p (div_pos hr (pow_pos (by norm_num : (0 : ℝ) < 2) k))).ne'
      (measure_ne_top _ _))

/-- The exact dyadic volume lower bound from the one-step physical-volume recurrence.
The recurrence is an explicit input; its Sobolev and cutoff producers are separate. -/
theorem intrinsic_ball_volume_lower_of_dyadic_recurrence (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)] {S q : ℝ} (hS : 0 < S) (hq : 1 < q)
    (hrec : ∀ (p : M) (r : ℝ), 0 < r → r ≤ 1 →
      Real.rpow ((riemannianVolumeMeasure I M g)
        {z | riemannianEDistOf g p z < ENNReal.ofReal (r / 2)}).toReal (1 / q) ≤
        (5 * S / r ^ 2) * ((riemannianVolumeMeasure I M g)
          {z | riemannianEDistOf g p z < ENNReal.ofReal r}).toReal)
    (p : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal
      ((Real.rpow (5 * S) (-(q / (q - 1))) *
        Real.rpow 2 (-(2 * q / (q - 1) ^ 2))) * Real.rpow r (2 * q / (q - 1))) ≤
      riemannianVolumeMeasure I M g {z | riemannianEDistOf g p z < ENNReal.ofReal r} := by
  let μ := riemannianVolumeMeasure I M g
  let V : ℝ → ℝ := fun s => (μ {z | riemannianEDistOf g p z < ENNReal.ofReal s}).toReal
  have hV (s : ℝ) (hs : 0 < s) : 0 < V s :=
    ENNReal.toReal_pos (physical_ball_pos g p hs).ne' (measure_ne_top _ _)
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hθ : 0 ≤ 1 / q := le_of_lt (one_div_pos.mpr hq0)
  have hθ1 : 1 / q < 1 := (div_lt_one hq0).mpr hq
  have hstep (k : ℕ) : (1 / q) * Real.log (V (r / (2 : ℝ) ^ (k + 1))) ≤
      Real.log (V (r / (2 : ℝ) ^ k)) +
        (Real.log (5 * S) - 2 * Real.log r) + (2 * Real.log 2) * k := by
    have hk : 0 < r / (2 : ℝ) ^ k := div_pos hr (pow_pos (by norm_num) _)
    have hk1 : r / (2 : ℝ) ^ k ≤ 1 :=
      (div_le_self hr.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hr1
    have hn : r / (2 : ℝ) ^ k / 2 = r / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ, div_div]
    have h := Real.log_le_log (Real.rpow_pos_of_pos (hV _ (half_pos hk)) (1 / q))
      (hrec p _ hk hk1)
    rw [Real.log_rpow (hV _ (half_pos hk)), hn] at h
    rw [Real.log_mul (div_pos (by positivity : 0 < 5 * S) (sq_pos_of_pos hk)).ne'
      (hV _ hk).ne', Real.log_div (by positivity : 5 * S ≠ 0) (sq_pos_of_pos hk).ne',
      Real.log_pow, Real.log_div hr.ne' (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne',
      Real.log_pow] at h
    convert h using 1; ring
  have h := lower_of_log_recurrence hθ hθ1
    (physical_ball_log_mul_pow_tendsto g p hr hθ hθ1) hstep
  have hqne : q ≠ 0 := hq0.ne'
  have hq1ne : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hlog : -(q / (q - 1)) * Real.log (5 * S) +
      -(2 * q / (q - 1) ^ 2) * Real.log 2 +
      (2 * q / (q - 1)) * Real.log r ≤ Real.log (V r) := by
    convert h using 1
    · field_simp
      ring
    · simp [V, μ]
  simp only [Real.rpow_eq_pow]
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
  apply (Real.log_le_log_iff (by positivity) (hV r hr)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity : 0 < 5 * S),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hr]
  exact hlog

end DifferentialGeometry.Geometry.Measure
