/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Convergence from a one-sided derivative bound

If `Y` is differentiable on `(a, ∞)`, bounded below there, and `Y' ≤ g` with `g` integrable on
`(a, ∞)`, then `Y(T)` has a finite limit as `T → ∞`. Here `Y'` itself need not be integrable.
Mathlib's `tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi` is the two-sided version, which
assumes `Y'` integrable.

Proof: fix `b > a`. The function `W(T) = Y(T) - ∫_b^T g` is antitone on `[b, ∞)`, since
`Y(t) - Y(s) ≤ ∫_s^t g` for `b ≤ s ≤ t` (`sub_le_integral_of_hasDeriv_right_of_le`). It is
bounded below by `inf Y - ∫ |g|`, so it converges. Also `∫_b^T g → ∫_{(b,∞)} g`.

Motivation: on the volume dichotomy page, after (3.4), `Y = Z_F/T ≥ 0` satisfies
`Y' ≤ -d Z_P/T² + 2 Z_{E₀}/T² + 4 Z_{SF}/T³`, where the first term is nonpositive and the two
error terms are integrable on `(4, ∞)`.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Topology

/-- A function on `(a, ∞)` that is bounded below and whose derivative is bounded above by an
integrable function has a finite limit at `∞`. -/
theorem tendsto_of_hasDerivAt_le_integrable {Y Y' g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ T ∈ Ioi a, HasDerivAt Y (Y' T) T) (hle : ∀ T ∈ Ioi a, Y' T ≤ g T)
    (hg : IntegrableOn g (Ioi a)) (hb : BddBelow (Y '' Ioi a)) :
    ∃ L, Tendsto Y atTop (𝓝 L) := by
  set b := a + 1 with hbdef
  have hab : a < b := by linarith
  have hsub : ∀ s t, b ≤ s → b ≤ t → uIcc s t ⊆ Ioi a := fun s t hs ht x hx =>
    hab.trans_le ((le_min hs ht).trans hx.1)
  have hgi : ∀ s t, b ≤ s → b ≤ t → IntervalIntegrable g volume s t := fun s t hs ht =>
    (hg.mono_set (hsub s t hs ht)).intervalIntegrable
  -- the increment bound `Y t - Y s ≤ ∫_s^t g` for `b ≤ s ≤ t`
  have hinc : ∀ s t, b ≤ s → s ≤ t → Y t - Y s ≤ ∫ u in s..t, g u := by
    intro s t hs hst
    have hI : Icc s t ⊆ Ioi a := by
      simpa [uIcc_of_le hst] using hsub s t hs (hs.trans hst)
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := Y') hst ?_ ?_
      (hg.mono_set hI) ?_
    · exact fun x hx => (hd x (hI hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (hI (Ioo_subset_Icc_self hx))).hasDerivWithinAt
    · exact fun x hx => hle x (hI (Ioo_subset_Icc_self hx))
  -- `W = Y - ∫_b g`, read through `max · b` so that it is antitone on all of `ℝ`
  set W : ℝ → ℝ := fun T => Y (max T b) - ∫ u in b..max T b, g u with hWdef
  have hWanti : Antitone W := by
    intro s t hst
    have hs : b ≤ max s b := le_max_right _ _
    have ht : b ≤ max t b := le_max_right _ _
    have hst' : max s b ≤ max t b := max_le_max hst le_rfl
    have hsplit : (∫ u in b..max t b, g u) - ∫ u in b..max s b, g u =
        ∫ u in max s b..max t b, g u :=
      intervalIntegral.integral_interval_sub_left (hgi b _ le_rfl ht) (hgi b _ le_rfl hs)
    have := hinc _ _ hs hst'
    simp only [hWdef]
    linarith
  -- `W` is bounded below
  obtain ⟨m, hm⟩ := hb
  have hWbdd : BddBelow (range W) := by
    refine ⟨m - ∫ u in Ioi a, |g u|, ?_⟩
    rintro _ ⟨T, rfl⟩
    have hT : b ≤ max T b := le_max_right _ _
    have hY : m ≤ Y (max T b) := hm ⟨max T b, hab.trans_le hT, rfl⟩
    have hint : (∫ u in b..max T b, g u) ≤ ∫ u in Ioi a, |g u| := by
      rw [intervalIntegral.integral_of_le hT]
      calc (∫ u in Ioc b (max T b), g u) ≤ |∫ u in Ioc b (max T b), g u| := le_abs_self _
        _ ≤ ∫ u in Ioc b (max T b), |g u| := abs_integral_le_integral_abs
        _ ≤ ∫ u in Ioi a, |g u| := by
          refine setIntegral_mono_set hg.abs (Eventually.of_forall fun _ => abs_nonneg _) ?_
          exact (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hab.le)).eventuallyLE
    simp only [hWdef]
    linarith
  have hWlim := tendsto_atTop_ciInf hWanti hWbdd
  have hmax : Tendsto (fun T : ℝ => max T b) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id
  have hIlim := intervalIntegral_tendsto_integral_Ioi b
    (hg.mono_set (Ioi_subset_Ioi hab.le)) hmax
  refine ⟨(⨅ T, W T) + ∫ u in Ioi b, g u, (hWlim.add hIlim).congr' ?_⟩
  filter_upwards [eventually_ge_atTop b] with T hT
  simp [hWdef, max_eq_left hT]

end RicciFlow.Analysis
