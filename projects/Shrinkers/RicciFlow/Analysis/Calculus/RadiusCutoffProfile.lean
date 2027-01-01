/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothCutoffBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.ENNReal.Lemmas
/-! # Radius cutoff profiles with spatial and squared-radius control

The extended-radius profile is continuous including at infinity. Its finite
radius formula is smooth, with a universal bound at spatial scale r and at
squared-radius scale r squared. Composing with a merely Lipschitz radius does
not assert a smooth spacetime cutoff.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ENNReal NNReal Topology ContDiff
namespace ENNReal

/-- The scalar precursor to the smooth regular-part cutoff, including infinite radii. -/
def radiusCutoffProfile (r : ℝ) (s : ℝ≥0∞) : ℝ :=
  1 - Real.smoothCutoff ((11 * r / 10) ^ 2) ((19 * r / 10) ^ 2)
    ((min s (ENNReal.ofReal (2 * r))).toReal ^ 2)

/-- One universal constant controls both spatial and squared-radius variations,
with the source transition margins and a genuine continuous value at infinity. -/
theorem exists_radiusCutoffProfile_bounds :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ r : ℝ, 0 < r →
      Continuous (radiusCutoffProfile r) ∧
      (∀ s : ℝ≥0∞, radiusCutoffProfile r s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s : ℝ≥0∞, s ≤ ENNReal.ofReal (11 * r / 10) → radiusCutoffProfile r s = 0) ∧
      (∀ s : ℝ≥0∞, ENNReal.ofReal (19 * r / 10) ≤ s → radiusCutoffProfile r s = 1) ∧
      let f : ℝ → ℝ := fun q =>
        1 - Real.smoothCutoff ((11 * r / 10) ^ 2) ((19 * r / 10) ^ 2) q
      let g : ℝ → ℝ := fun s => f (s ^ 2)
      ContDiff ℝ ∞ g ∧
      (∀ s : ℝ, 0 ≤ s → radiusCutoffProfile r (ENNReal.ofReal s) = g s) ∧
      LipschitzWith (B / r.toNNReal) g ∧ LipschitzWith (B / (r ^ 2).toNNReal) f := by
  obtain ⟨D, hD, hDb⟩ := Real.exists_pos_deriv_smoothCutoff_bound
  let B : ℝ≥0 := ⟨4 * D, by positivity⟩
  refine ⟨B, ?_, ?_⟩
  · change (0 : ℝ) < 4 * D
    positivity
  intro r hr
  let a : ℝ := 11 * r / 10
  let b : ℝ := 19 * r / 10
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a ^ 2 < b ^ 2 := by dsimp [a, b]; nlinarith [sq_pos_of_pos hr]
  have hwidth : r ^ 2 ≤ b ^ 2 - a ^ 2 := by dsimp [a, b]; nlinarith [sq_nonneg r]
  have hfin (s : ℝ≥0∞) : min s (ENNReal.ofReal (2 * r)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have htr : Continuous (fun s : ℝ≥0∞ => (min s (ENNReal.ofReal (2 * r))).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous
      (continuous_id.min continuous_const) hfin
  let f : ℝ → ℝ := fun q => 1 - Real.smoothCutoff (a ^ 2) (b ^ 2) q
  let g : ℝ → ℝ := fun s => f (s ^ 2)
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub (Real.contDiff_smoothCutoff _ _)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.pow 2)
  have hzero (s : ℝ≥0∞) (hs : s ≤ ENNReal.ofReal a) : radiusCutoffProfile r s = 0 := by
    have ht := ENNReal.toReal_le_of_le_ofReal ha ((min_le_left s (ENNReal.ofReal (2 * r))).trans hs)
    have hsq : (min s (ENNReal.ofReal (2 * r))).toReal ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg ht 2
    exact sub_eq_zero.mpr (Real.smoothCutoff_eq_one hab hsq).symm
  have hone (s : ℝ≥0∞) (hs : ENNReal.ofReal b ≤ s) : radiusCutoffProfile r s = 1 := by
    have ht : b ≤ (min s (ENNReal.ofReal (2 * r))).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hfin s)).mp
        (le_min hs (ENNReal.ofReal_le_ofReal (by dsimp [b]; linarith)))
    have hsq := pow_le_pow_left₀ hb ht 2
    change 1 - Real.smoothCutoff (a ^ 2) (b ^ 2) _ = 1
    rw [Real.smoothCutoff_eq_zero hab hsq, sub_zero]
  have heq (s : ℝ) (hs : 0 ≤ s) : radiusCutoffProfile r (ENNReal.ofReal s) = g s := by
    by_cases hsr : s ≤ 2 * r
    · simp only [radiusCutoffProfile, min_eq_left (ENNReal.ofReal_le_ofReal hsr),
        ENNReal.toReal_ofReal hs, g, f, a, b]
    · have hbs : b ≤ s := by dsimp [b]; linarith
      rw [hone _ (ENNReal.ofReal_le_ofReal hbs)]
      dsimp only [g, f]
      rw [Real.smoothCutoff_eq_zero hab (pow_le_pow_left₀ hb hbs 2), sub_zero]
  have hfder (q : ℝ) : deriv f q = -deriv (Real.smoothCutoff (a ^ 2) (b ^ 2)) q := by
    have hd := (hasDerivAt_const q (1 : ℝ)).sub
      (((Real.contDiff_smoothCutoff (a ^ 2) (b ^ 2)).differentiable
        (by norm_num) q).hasDerivAt)
    convert! hd.deriv using 1
    simp only [zero_sub]
  have hbf (q : ℝ) : |deriv f q| ≤ D / r ^ 2 := by
    rw [hfder q, abs_neg]
    exact (hDb _ _ hab q).trans
      (div_le_div_of_nonneg_left hD.le (sq_pos_of_pos hr) hwidth)
  have hbg (s : ℝ) : |deriv g s| ≤ 4 * D / r := by
    by_cases hs : |s| ≤ 2 * r
    · have hd : deriv g s = deriv f (s ^ 2) * (2 * s) := by
        simpa only [g, Function.comp_def, Pi.pow_apply, id_eq, Nat.reduceSub,
          pow_one, mul_one, Nat.cast_ofNat] using
          (((hf.differentiable (by norm_num) (s ^ 2)).hasDerivAt).comp s
            ((hasDerivAt_id s).pow 2)).deriv
      rw [hd, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      calc
        |deriv f (s ^ 2)| * (2 * |s|) ≤ D / r ^ 2 * (2 * |s|) :=
          mul_le_mul_of_nonneg_right (hbf _) (by positivity)
        _ ≤ D / r ^ 2 * (4 * r) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * D / r := by field_simp
    · have hbs : b ^ 2 < s ^ 2 := by
        have hh : 2 * r < |s| := lt_of_not_ge hs
        have hbabs : b < |s| := by dsimp [b]; linarith
        have hsq := pow_lt_pow_left₀ hbabs hb (by decide : (2 : ℕ) ≠ 0)
        simpa only [sq_abs] using hsq
      have he : g =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [((continuous_id.pow 2).tendsto s).eventually (isOpen_Ioi.mem_nhds hbs)]
          with t ht
        change b ^ 2 < t ^ 2 at ht
        dsimp only [g, f]
        rw [Real.smoothCutoff_eq_zero hab ht.le, sub_zero]
      rw [he.deriv_eq, deriv_const, abs_zero]
      positivity
  refine ⟨?_, ?_, hzero, hone, hg, heq, ?_, ?_⟩
  · exact continuous_const.sub ((Real.contDiff_smoothCutoff _ _).continuous.comp (htr.pow 2))
  · intro s
    have h := Real.smoothCutoff_mem_Icc (a ^ 2) (b ^ 2)
      ((min s (ENNReal.ofReal (2 * r))).toReal ^ 2)
    change 1 - Real.smoothCutoff (a ^ 2) (b ^ 2) _ ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [h.1, h.2]
  · apply lipschitzWith_of_nnnorm_deriv_le (hg.differentiable (by norm_num))
    intro s
    change ‖deriv g s‖ ≤ (B : ℝ) / (r.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hr.le]
    exact hbg s
  · apply lipschitzWith_of_nnnorm_deriv_le (hf.differentiable (by norm_num))
    intro q
    change ‖deriv f q‖ ≤ (B : ℝ) / ((r ^ 2).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (sq_nonneg r)]
    change |deriv f q| ≤ 4 * D / r ^ 2
    exact (hbf q).trans
      (div_le_div_of_nonneg_right (show D ≤ 4 * D by linarith) (sq_nonneg r))

end ENNReal
