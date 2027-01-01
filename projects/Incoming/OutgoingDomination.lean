/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Domination of the outgoing volumes on the common open set

Use the time comparison and the upper barrier before applying the scalar
equation. Only the limit of the potential is taken at time zero.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace MMPCheck.Projective

/-- Subtract the explicit logarithmic term so that the derivative becomes
decreasing. The secant from zero then bounds the derivative at the right end. -/
theorem outgoing_speed_of_barrier {T U A β : ℝ} {F V W : ℝ → ℝ}
    (h₀ : Tendsto F (𝓝[>] 0) (𝓝 U))
    (hF : ∀ x ∈ Ioo 0 T, HasDerivAt F (V x) x)
    (hV : ∀ x ∈ Ioo 0 T, HasDerivAt V (W x) x)
    (hW : ∀ x ∈ Ioo 0 T, W x ≤ β / x)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (barrier : F t - U ≤ A * t) :
    V t ≤ A + β := by
  let H := fun x => F x - β * (x * Real.log x)
  let D := fun x => V x - β * (Real.log x + 1)
  have hH (x : ℝ) (hx : x ∈ Ioo 0 T) : HasDerivAt H (D x) x :=
    (hF x hx).sub ((Real.hasDerivAt_mul_log hx.1.ne').const_mul β)
  have hD (x : ℝ) (hx : x ∈ Ioo 0 T) : HasDerivAt D (W x - β * x⁻¹) x :=
    (hV x hx).sub (((Real.hasDerivAt_log hx.1.ne').add_const 1).const_mul β)
  have anti : AntitoneOn D (Ioo 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hD x (interior_subset hx)).deriv, sub_nonpos, ← div_eq_mul_inv]
    exact hW x (interior_subset hx)
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun s : ℝ => s * Real.log s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (Real.continuous_mul_log.tendsto 0).comp hid
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 U) := by
    simpa only [mul_zero, sub_zero] using h₀.sub (hlog.const_mul β)
  have hl : Tendsto (fun s => D t * (t - s)) (𝓝[>] 0) (𝓝 (D t * t)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := t)).sub hid).const_mul (D t)
  have slope : D t * t ≤ H t - U := by
    apply le_of_tendsto_of_tendsto hl ((tendsto_const_nhds (x := H t)).sub hlim)
    have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    filter_upwards [hpos, (gt_mem_nhds ht.1).filter_mono nhdsWithin_le_nhds] with s hs hst
    have inside : Icc s t ⊆ Ioo 0 T := fun _ hx =>
      ⟨hs.trans_le hx.1, hx.2.trans_lt ht.2⟩
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope H D hst
      (fun x hx => (hH x (inside hx)).continuousAt.continuousWithinAt)
      (fun x hx => hH x (inside (Ioo_subset_Icc_self hx)))
    exact (le_div_iff₀ (sub_pos.mpr hst)).mp
      ((anti (inside (Ioo_subset_Icc_self hu)) ht hu.2.le).trans_eq he)
  apply (mul_le_mul_iff_left₀ ht.1).mp
  dsimp only [D, H] at slope
  linarith only [barrier, slope]

/-- The scalar equation uses the top exterior power. The Riemannian volume
therefore has the additional divisor n factorial. The dominating measure
is a fixed multiple of the incoming adapted volume. -/
theorem outgoing_volume_domination {G : Type*} [MeasurableSpace G]
    (μ : ℝ → Measure G) (Ωplus Ωminus : Measure G) [IsFiniteMeasure Ωminus]
    (n : ℕ) (T C : ℝ) (hT : 0 < T) (U P : G → ℝ) (F V W : ℝ → G → ℝ)
    (hratio : Ωminus = Ωplus.withDensity (fun x => ENNReal.ofReal (Real.exp (P x))))
    (h₀ : ∀ x, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (U x)))
    (hF : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (fun s => F s x) (V t x) t)
    (hV : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (fun s => V s x) (W t x) t)
    (hW : ∀ x t, t ∈ Ioo 0 T → W t x ≤ 2 * (n : ℝ) / t)
    (barrier : ∀ᶠ t in 𝓝[>] 0, ∀ x, F t x - U x ≤ (2 * P x + C) * t)
    (scalar : ∀ᶠ t in 𝓝[>] 0, μ t = Ωplus.withDensity
      (fun x => ENNReal.ofReal (Real.exp (V t x / 2) / (n.factorial : ℝ)))) :
    let ν := ENNReal.ofReal (Real.exp (C / 2 + n) / (n.factorial : ℝ)) • Ωminus
    IsFiniteMeasure ν ∧ ∀ᶠ t in 𝓝[>] 0, μ t ≤ ν := by
  intro ν
  constructor
  · constructor
    unfold ν
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [barrier, scalar, pos, (gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds]
    with t hb hs ht htT
  unfold ν
  rw [hs, hratio, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine ae_of_all _ fun x => ?_
  have hv := outgoing_speed_of_barrier (F := fun s => F s x) (V := fun s => V s x)
    (W := fun s => W s x) (h₀ x) (hF x) (hV x) (hW x) ⟨ht, htT⟩ (hb x)
  have hh : V t x / 2 ≤ C / 2 + n + P x := by linarith only [hv]
  have hk : 0 ≤ Real.exp (C / 2 + n) / (n.factorial : ℝ) := by positivity
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hk, div_mul_eq_mul_div,
    ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hh)
    (by positivity))

end MMPCheck.Projective
