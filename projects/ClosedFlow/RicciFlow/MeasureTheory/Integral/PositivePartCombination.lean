/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.PowerHolder
import Mathlib.Tactic.Positivity

/-! # Lp estimates from disjoint positive and negative parts -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
/-- Estimates on the two positive parts, with disjointly restricted controls,
combine without losing a constant in the Lp norm. -/
lemma lpNorm_le_of_posPart_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h N : X → ℝ} (hmeas : Measurable h) {p : ℝ} (hp : 0 < p)
    (hh : MemLp h (ENNReal.ofReal p) μ) (hN : MemLp N (ENNReal.ofReal p) μ)
    (hN0 : ∀ x, 0 ≤ N x) {C : ℝ} (hC : 0 ≤ C)
    (hpos : lpNorm (fun x => max (h x) 0) (ENNReal.ofReal p) μ ≤
      C * lpNorm ({x | 0 < h x}.indicator N) (ENNReal.ofReal p) μ)
    (hneg : lpNorm (fun x => max (-h x) 0) (ENNReal.ofReal p) μ ≤
      C * lpNorm ({x | h x < 0}.indicator N) (ENNReal.ofReal p) μ) :
    lpNorm h (ENNReal.ofReal p) μ ≤ C * lpNorm N (ENNReal.ofReal p) μ := by
  classical
  let w : X → ℝ := fun x => max (h x) 0
  let v : X → ℝ := fun x => max (-h x) 0
  let G : X → ℝ := {x | 0 < h x}.indicator N
  let F : X → ℝ := {x | h x < 0}.indicator N
  have hw0 (x : X) : 0 ≤ w x := le_max_right _ _
  have hv0 (x : X) : 0 ≤ v x := le_max_right _ _
  have hG0 (x : X) : 0 ≤ G x := Set.indicator_nonneg (fun x _ => hN0 x) x
  have hF0 (x : X) : 0 ≤ F x := Set.indicator_nonneg (fun x _ => hN0 x) x
  have hw : MemLp w (ENNReal.ofReal p) μ := hh.mono
    (hmeas.max measurable_const).aestronglyMeasurable (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)))
  have hv : MemLp v (ENNReal.ofReal p) μ := hh.mono
    (hmeas.neg.max measurable_const).aestronglyMeasurable (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv0 x), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _)))
  have hG : MemLp G (ENNReal.ofReal p) μ :=
    hN.indicator (measurableSet_lt measurable_const hmeas)
  have hF : MemLp F (ENNReal.ofReal p) μ :=
    hN.indicator (measurableSet_lt hmeas measurable_const)
  have hi {u : X → ℝ} (hu : MemLp u (ENNReal.ofReal p) μ) (hu0 : ∀ x, 0 ≤ u x) :
      Integrable (fun x => (u x) ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs, abs_of_nonneg (hu0 _)]
      using hu.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hsplit (x : X) : |h x| ^ p = (w x) ^ p + (v x) ^ p := by
    rcases le_total 0 (h x) with hx | hx
    · simp [w, v, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
        abs_of_nonneg hx, Real.zero_rpow hp.ne']
    · simp [w, v, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx),
        abs_of_nonpos hx, Real.zero_rpow hp.ne']
  have hnorm : (lpNorm h (ENNReal.ofReal p) μ) ^ p =
      (lpNorm w (ENNReal.ofReal p) μ) ^ p + (lpNorm v (ENNReal.ofReal p) μ) ^ p := by
    rw [← lpNorm_fun_abs hh.aestronglyMeasurable,
      lpNorm_rpow_eq_integral_of_nonneg (by simpa only [Real.norm_eq_abs] using
        hh.aestronglyMeasurable.norm) (fun x => abs_nonneg (h x)) hp,
      lpNorm_rpow_eq_integral_of_nonneg hw.aestronglyMeasurable hw0 hp,
      lpNorm_rpow_eq_integral_of_nonneg hv.aestronglyMeasurable hv0 hp]
    simp_rw [hsplit]
    exact integral_add (hi hw hw0) (hi hv hv0)
  have hGF : (lpNorm G (ENNReal.ofReal p) μ) ^ p +
      (lpNorm F (ENNReal.ofReal p) μ) ^ p ≤ (lpNorm N (ENNReal.ofReal p) μ) ^ p := by
    rw [lpNorm_rpow_eq_integral_of_nonneg hG.aestronglyMeasurable hG0 hp,
      lpNorm_rpow_eq_integral_of_nonneg hF.aestronglyMeasurable hF0 hp,
      lpNorm_rpow_eq_integral_of_nonneg hN.aestronglyMeasurable hN0 hp,
      ← integral_add (hi hG hG0) (hi hF hF0)]
    apply integral_mono ((hi hG hG0).add (hi hF hF0)) (hi hN hN0)
    intro x
    change (G x) ^ p + (F x) ^ p ≤ (N x) ^ p
    rcases lt_trichotomy (h x) 0 with hx | hx | hx
    · simp [G, F, hx, not_lt.mpr hx.le, Real.zero_rpow hp.ne']
    · simp [G, F, hx, Real.zero_rpow hp.ne', Real.rpow_nonneg (hN0 x) p]
    · simp [G, F, hx, not_lt.mpr hx.le, Real.zero_rpow hp.ne']
  apply (Real.rpow_le_rpow_iff lpNorm_nonneg (mul_nonneg hC lpNorm_nonneg) hp).mp
  rw [hnorm, Real.mul_rpow hC lpNorm_nonneg]
  have hp1 := Real.rpow_le_rpow lpNorm_nonneg hpos hp.le
  have hp2 := Real.rpow_le_rpow lpNorm_nonneg hneg hp.le
  rw [Real.mul_rpow hC lpNorm_nonneg] at hp1 hp2
  exact (add_le_add hp1 hp2).trans (by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hGF (Real.rpow_nonneg hC p))
end MeasureTheory
