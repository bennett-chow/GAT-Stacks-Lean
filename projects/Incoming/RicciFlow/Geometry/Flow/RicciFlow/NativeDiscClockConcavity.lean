/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLimit

/-! # The positive restart limit and both tangent inequalities -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A two-clock comparison after every positive restart.
No value or derivative at time zero enters the conclusion. -/
def nativeDiscClockConcavityContract : Prop :=
  ∀ (T d : ℝ) (f v : ℝ → ℝ),
    (∀ t ∈ Ioo 0 T, HasDerivAt f (v t) t) →
    (∀ r b p q u w : ℝ, 0 < r → 0 < b → 0 ≤ p → 0 ≤ q → p + q = 1 →
      0 < u → 0 < w → p * u + q * w = 1 →
      r + b < T → r + u * b < T → r + w * b < T →
      p * f (r + u * b) + q * f (r + w * b) ≤ f (r + b) +
        b * (p * u * (d * Real.log u) + q * w * (d * Real.log w))) →
    ConcaveOn ℝ (Ioo 0 T) (fun t => f t - d * t * Real.log t) ∧
    AntitoneOn (fun t => v t - d * Real.log t) (Ioo 0 T) ∧
    ∀ t ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T,
      0 ≤ (b - t) * v t + f t - f b + d * (b * Real.log (b / t) - (b - t))

private lemma clock_cost (x z p d : ℝ) (hx : 0 < x) (hz : 0 < z) :
    z * (p * (x / z) * (d * Real.log (x / z))) =
      p * (d * (x * Real.log x)) - p * x * (d * Real.log z) := by
  rw [Real.log_div hx.ne' hz.ne']
  field_simp

private lemma clock_tangent {T t b u : ℝ} {F : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ioo 0 T) F) (ht : t ∈ Ioo 0 T)
    (hb : b ∈ Ioo 0 T) (hd : HasDerivAt F u t) :
    F b - F t ≤ (b - t) * u := by
  rcases lt_trichotomy t b with h | h | h
  · have hs := hc.slope_le_of_hasDerivAt ht hb h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h), mul_comm u] at hs
    exact hs
  · rw [h, sub_self, sub_self, zero_mul]
  · have hs := hc.le_slope_of_hasDerivAt hb ht h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

/-- Use two fixed proper endpoints. Only the time offsets
vary as the positive restart tends to zero. -/
theorem native_disc_clock_concavity : nativeDiscClockConcavityContract := by
  intro T d f v hd h
  let F := fun r t => f t - d * ((t - r) * Real.log (t - r))
  have hc : ConcaveOn ℝ (Ioo 0 T) (F 0) := by
    refine ⟨convex_Ioo _ _, ?_⟩
    intro x hx y hy p q hp hq hsum
    let z := p * x + q * y
    have hz : z ∈ Ioo 0 T := convex_Ioo (𝕜 := ℝ) _ _ hx hy hp hq hsum
    have hcont (t : ℝ) : Continuous (fun r => F r t) :=
      continuous_const.sub (continuous_const.mul
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)))
    change p * F 0 x + q * F 0 y ≤ F 0 z
    have ht (t) := (hcont t).continuousAt (x := 0)
    apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      ((((ht x).const_mul p).add ((ht y).const_mul q)).tendsto.mono_left nhdsWithin_le_nhds)
      ((ht z).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hx.1 (lt_min hy.1 hz.1))] with r hr
    obtain ⟨hrx, hrest⟩ := lt_min_iff.mp hr.2
    obtain ⟨hry, hrz⟩ := lt_min_iff.mp hrest
    have hb := sub_pos.mpr hrz
    have he : p * (x - r) + q * (y - r) = z - r := by
      dsimp only [z]
      linarith only [congrArg (fun c => c * r) hsum]
    have hw : p * ((x - r) / (z - r)) + q * ((y - r) / (z - r)) = 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, he, div_self hb.ne']
    have iden (w : ℝ) : r + (w - r) / (z - r) * (z - r) = w := by
      rw [div_mul_cancel₀ _ hb.ne', add_sub_cancel]
    have hi := h r (z - r) p q _ _ hr.1 hb hp hq hsum
      (div_pos (sub_pos.mpr hrx) hb) (div_pos (sub_pos.mpr hry) hb) hw
      (by rw [add_sub_cancel]; exact hz.2) (by rw [iden]; exact hx.2) (by rw [iden]; exact hy.2)
    rw [iden, iden, add_sub_cancel, mul_add (z - r),
      clock_cost _ _ p d (sub_pos.mpr hrx) hb, clock_cost _ _ q d (sub_pos.mpr hry) hb] at hi
    change p * F r x + q * F r y ≤ F r z
    dsimp only [F]
    linarith only [hi, congrArg (fun c => c * (d * Real.log (z - r))) he]
  have hd' (t) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (F 0) (v t - d * (Real.log t + 1)) t := by
    simpa only [F, sub_zero] using!
      (hd t ht).sub ((Real.hasDerivAt_mul_log ht.1.ne').const_mul d)
  refine ⟨by simpa only [F, sub_zero, mul_assoc] using hc, ?_, ?_⟩
  · intro x hx y hy hxy
    have ha := hc.antitoneOn_deriv (fun t ht => (hd' t ht).differentiableAt) hx hy hxy
    rw [(hd' x hx).deriv, (hd' y hy).deriv] at ha
    linarith only [ha]
  · intro t ht b hb
    have ha := clock_tangent hc ht hb (hd' t ht)
    simp only [F, sub_zero] at ha
    rw [Real.log_div hb.1.ne' ht.1.ne']
    linarith only [ha]

end DifferentialGeometry.PDE.RicciFlow
end
