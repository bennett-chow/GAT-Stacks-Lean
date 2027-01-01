/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Changing minimizers and the upper right derivative

Source: DG Stacks, *Geometric Measure Theory · Changing minimizers and the upper right derivative*
(`geometric-measure-theory/switching-caps.html`).

The upper right derivative `D⁺A(t₀) = limsup_{h↓0} (A(t₀ + h) - A(t₀))/h` is bounded by `C`
exactly when, for every `ε > 0`, the forward quotients are eventually at most `C + ε`. We state
the bounds in that form, which avoids junk values of `limsup` for unbounded quotients.

* `competitor_bound`: if `A ≤ B` for times just after `t₀`, `A(t₀) = B(t₀)`, and `B` has right
  derivative `B'` at `t₀`, then `D⁺A(t₀) ≤ B'`;
* `perturbed_competitor`: if `A(t₀ + h) ≤ B_h(t₀ + h)`, the initial excess
  `δ_h = B_h(t₀) - A(t₀)` is `o(h)`, and the quotients of `B_h` are at most `C + o(1)`, then
  `D⁺A(t₀) ≤ C`;
* `caps_least`: the smaller of the cap areas `2π(1 - t)` and `2π(1 + t)` equals `2π(1 - |t|)`,
  with right derivative `-2π` and left derivative `2π` at `0`, and for `t > 0` the southern
  cap area exceeds this minimum by `4πt`; that the caps are least disks is not proved here;
* `separate_derivatives`: for `h > 0`, `B_h(t) = √(h⁴ + t²)` lies above `A(t) = t`, has
  derivative `0` at `t = 0` and initial excess `h²`, yet its quotient at step `h` is
  `√(1 + h²) - h`, which tends to `1`.

Not proved here: the transport of a least disk along a moving loop, the disk variation inequality
`B'(t₀) ≤ -2π - (1/2) R_min A(t₀)`, and its use in finite extinction.
-/

namespace RicciFlow.Geometry.GMT.SwitchingCaps

open Filter Topology

/-- A competitor above `A` touching at `t₀` bounds the upper right derivative of `A`. -/
theorem competitor_bound {A B : ℝ → ℝ} {t₀ B' : ℝ}
    (hB : HasDerivWithinAt B B' (Set.Ici t₀) t₀) (h0 : A t₀ = B t₀)
    (hle : ∀ᶠ t in nhdsWithin t₀ (Set.Ioi t₀), A t ≤ B t) :
    ∀ ε > 0, ∀ᶠ t in nhdsWithin t₀ (Set.Ioi t₀), (A t - A t₀) / (t - t₀) ≤ B' + ε := by
  intro ε hε
  have hB' := hB.Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hB'
  have hev := hB'.eventually (gt_mem_nhds (show B' < B' + ε by linarith))
  filter_upwards [hev, hle, self_mem_nhdsWithin] with t h1 h2 h3
  rw [slope_def_field] at h1
  have hpos : 0 < t - t₀ := sub_pos.mpr h3
  calc (A t - A t₀) / (t - t₀) ≤ (B t - B t₀) / (t - t₀) := by
        apply div_le_div_of_nonneg_right _ hpos.le; linarith
    _ ≤ B' + ε := h1.le

/-- Competitors with `o(h)` initial excess bound the upper right derivative of `A`. -/
theorem perturbed_competitor {A : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {t₀ C : ℝ}
    (hle : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), A (t₀ + h) ≤ B h (t₀ + h))
    (hδ : Filter.Tendsto (fun h => (B h t₀ - A t₀) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hq : ∀ ε > 0, ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (B h (t₀ + h) - B h t₀) / h ≤ C + ε) :
    ∀ ε > 0, ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (A (t₀ + h) - A t₀) / h ≤ C + ε := by
  intro ε hε
  have h1 := hq (ε / 2) (by linarith)
  have h2 := hδ.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
  filter_upwards [hle, h1, h2, self_mem_nhdsWithin] with h ha hb hc hd
  have hpos : (0 : ℝ) < h := hd
  simp only [Real.dist_eq, sub_zero] at hc
  have habs := (abs_lt.mp hc).2
  have key : (A (t₀ + h) - A t₀) / h ≤
      (B h (t₀ + h) - B h t₀) / h + (B h t₀ - A t₀) / h := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hpos.le; linarith
  linarith

/-- The smaller cap area is `2π(1 - |t|)`; its one-sided derivatives at `0`; the cap excess. -/
theorem caps_least :
    (∀ t : ℝ, min (2 * Real.pi * (1 - t)) (2 * Real.pi * (1 + t)) = 2 * Real.pi * (1 - |t|)) ∧
      HasDerivWithinAt (fun t : ℝ => min (2 * Real.pi * (1 - t)) (2 * Real.pi * (1 + t)))
        (-(2 * Real.pi)) (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ => min (2 * Real.pi * (1 - t)) (2 * Real.pi * (1 + t)))
        (2 * Real.pi) (Set.Iic 0) 0 ∧
      (∀ t : ℝ, 0 < t →
        2 * Real.pi * (1 + t) - min (2 * Real.pi * (1 - t)) (2 * Real.pi * (1 + t)) =
          4 * Real.pi * t) := by
  have hmin : ∀ t : ℝ,
      min (2 * Real.pi * (1 - t)) (2 * Real.pi * (1 + t)) = 2 * Real.pi * (1 - |t|) := by
    intro t
    have hp := Real.pi_pos
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, min_eq_left (by nlinarith)]
    · rw [abs_of_nonpos ht, min_eq_right (by nlinarith)]; ring
  refine ⟨hmin, ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * (1 - t)) (-(2 * Real.pi)) 0 := by
      simpa using HasDerivAt.const_mul (2 * Real.pi) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    refine hd.hasDerivWithinAt.congr (fun t ht => ?_) ?_
    · rw [hmin, abs_of_nonneg (show (0 : ℝ) ≤ t from ht)]
    · rw [hmin, abs_zero]
  · have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * (1 + t)) (2 * Real.pi) 0 := by
      simpa using HasDerivAt.const_mul (2 * Real.pi) ((hasDerivAt_id (0 : ℝ)).const_add 1)
    refine hd.hasDerivWithinAt.congr (fun t ht => ?_) ?_
    · rw [hmin, abs_of_nonpos (show t ≤ (0 : ℝ) from ht)]; ring
    · rw [hmin, abs_zero]; ring
  · intro t ht
    rw [hmin, abs_of_pos ht]; ring

/-- `√(h⁴ + t²)` lies above `t`, is flat at `0`, yet has quotient `√(1 + h²) - h`. -/
theorem separate_derivatives {h : ℝ} (hh : 0 < h) :
    (∀ t : ℝ, t ≤ Real.sqrt (h ^ 4 + t ^ 2)) ∧
      HasDerivAt (fun t : ℝ => Real.sqrt (h ^ 4 + t ^ 2)) 0 0 ∧
      Real.sqrt (h ^ 4 + 0 ^ 2) - 0 = h ^ 2 ∧
      (Real.sqrt (h ^ 4 + h ^ 2) - Real.sqrt (h ^ 4 + 0 ^ 2)) / h = Real.sqrt (1 + h ^ 2) - h := by
  refine ⟨fun t => ?_, ?_, ?_, ?_⟩
  · calc t ≤ |t| := le_abs_self t
      _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  · have hne : (h ^ 4 + (0 : ℝ) ^ 2) ≠ 0 := by positivity
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add (h ^ 4)).sqrt hne
  · have e1 : h ^ 4 + (0 : ℝ) ^ 2 = (h ^ 2) ^ 2 := by ring
    rw [e1, Real.sqrt_sq (by positivity)]; ring
  · have e1 : h ^ 4 + (0 : ℝ) ^ 2 = (h ^ 2) ^ 2 := by ring
    have e2 : h ^ 4 + h ^ 2 = h ^ 2 * (1 + h ^ 2) := by ring
    rw [e1, e2, Real.sqrt_sq (by positivity), Real.sqrt_mul' _ (by positivity),
      Real.sqrt_sq hh.le]
    field_simp

/-- The quotient `√(1 + h²) - h` tends to `1` as `h ↓ 0`. -/
theorem separate_derivatives_limit :
    Filter.Tendsto (fun h : ℝ => Real.sqrt (1 + h ^ 2) - h) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
  have hc : Continuous (fun h : ℝ => Real.sqrt (1 + h ^ 2) - h) := by fun_prop
  convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
  simp

end RicciFlow.Geometry.GMT.SwitchingCaps
