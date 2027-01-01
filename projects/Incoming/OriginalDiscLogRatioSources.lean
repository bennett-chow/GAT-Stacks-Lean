/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogRatio
import OriginalDiscLogSumSources

/-! # One projective pole on a proper affine window -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Fix the scale, coercivity and growth constants before the
chart, base point, tangent direction and clock. The background
is given at its two original endpoints. -/
def nativeDiscStrictPoleContract : Prop :=
  ∀ {E ι J L : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [Fintype J] [Fintype L] (d K : ℕ) (S b c₀ c₁ δ : ℝ),
    0 < d → 0 < K → 0 ≤ b → b < S → 0 < c₀ → 0 < c₁ → 0 < δ →
    ∃ (κ c D : ℝ), 0 < κ ∧ 0 < c ∧ 0 < D ∧
    ∀ (w : ι → E → ℂ) (z : J → E → ℂ) (F : L → ι → E → ℂ)
      (p : E) (k : ι) (P A q h : E → ℝ) (C R : ℝ),
      (∀ j, ContDiffAt ℂ 2 (w j) p) → (∀ j, ContDiffAt ℂ 2 (z j) p) →
      (∀ r j, ContDiffAt ℂ 2 (F r j) p) → w k p ≠ 0 → (∃ j, z j p ≠ 0) →
      (∃ r j, F r j p ≠ 0) → (∀ᶠ y in 𝓝 p, ∀ r j, F r j y * w k y = F r k y * w j y) →
      0 < C → R ∈ Ioc (0 : ℝ) 1 → δ * R ^ K ≤ q p → q p ≤ 1 →
      let u := fun y => Real.log (∑ j, ‖w j y‖ ^ 2)
      let t := fun y => ∑ j, ‖z j y‖ ^ 2
      let θ := fun v => nativeDiscLevi (Real.log ∘ t) p v
      (∀ᶠ y in 𝓝 p, q y = (∑ r, ∑ j, ‖F r j y‖ ^ 2) / (C * t y ^ d)) →
      (∀ v, c₁ * h v ≤ nativeDiscLevi u p v) →
      (∀ v, c₀ * θ v ≤ nativeDiscLevi P p v) →
      (∀ v, 0 ≤ nativeDiscLevi P p v + S * nativeDiscLevi A p v) →
      let B := fun y => κ * Real.log (q y)
      (-D) * (1 - Real.log R) ≤ B p ∧ B p ≤ 0 ∧ ContDiffAt ℝ 2 B p ∧
      ∀ a ∈ Icc (0 : ℝ) b, ∀ v, c * h v ≤
        nativeDiscLevi P p v + a * nativeDiscLevi A p v + nativeDiscLevi B p v

private lemma pole_growth {K : ℕ} {δ R q κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hR : R ∈ Ioc (0 : ℝ) 1) (hl : δ * R ^ K ≤ q) (hu : q ≤ 1) :
    -(κ * (|Real.log δ| + K)) * (1 - Real.log R) ≤ κ * Real.log q ∧
      κ * Real.log q ≤ 0 := by
  have hp := mul_pos hδ (pow_pos hR.1 K)
  have he := Real.log_le_log hp hl
  rw [Real.log_mul hδ.ne' (pow_pos hR.1 K).ne', Real.log_pow] at he
  have hr := Real.log_nonpos hR.1.le hR.2
  have hb : -(|Real.log δ| + K) * (1 - Real.log R) ≤ Real.log q := by
    linarith only [he, neg_abs_le (Real.log δ), Nat.cast_nonneg (α := ℝ) K,
      mul_nonpos_of_nonneg_of_nonpos (abs_nonneg (Real.log δ)) hr]
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hκ.le (Real.log_nonpos (hp.le.trans hl) hu)⟩
  convert mul_le_mul_of_nonneg_left hb hκ.le using 1
  ring

private lemma pole_margin {S b a c₀ κ d θ P A : ℝ} (hS : 0 < S)
    (ha : a ∈ Icc (0 : ℝ) b) (hb : b < S) (hc : 0 < c₀)
    (hs : κ * d ≤ (1 - b / S) * c₀) (ht : 0 ≤ θ)
    (hp : c₀ * θ ≤ P) (he : 0 ≤ P + S * A) : κ * d * θ ≤ P + a * A := by
  have hm := div_le_div_of_nonneg_right ha.2 hS.le
  have hl : 0 ≤ 1 - a / S :=
    sub_nonneg.mpr (hm.trans (div_le_one_of_le₀ hb.le hS.le))
  have hk := hs.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hm 1) hc.le)
  calc
    κ * d * θ ≤ (1 - a / S) * c₀ * θ := mul_le_mul_of_nonneg_right hk ht
    _ ≤ (1 - a / S) * P := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp hl
    _ ≤ (1 - a / S) * P + a / S * (P + S * A) :=
      le_add_of_nonneg_right (mul_nonneg (div_nonneg ha.1 hS.le) he)
    _ = P + a * A := by field_simp; ring

/-- Use the same scale in every chart even if the chosen model
coordinate and the set of active rows change. -/
theorem native_disc_strict_pole : nativeDiscStrictPoleContract := by
  intro E ι J L _ _ _ _ _ d K S b c₀ c₁ δ hd hK hb hS hc hm hδ
  have hs := hb.trans_lt hS
  let m := (1 - b / S) * c₀
  have hm' : 0 < m := mul_pos (sub_pos.mpr ((div_lt_one hs).mpr hS)) hc
  let κ := m / (2 * d)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk : 0 < κ := by unfold κ; positivity
  have hκ : κ * d ≤ m := by
    calc
      κ * d = m / 2 := by unfold κ; field_simp
      _ ≤ m := half_le_self hm'.le
  refine ⟨κ, κ * c₁, κ * (|Real.log δ| + K), hk, mul_pos hk hm, by positivity, ?_⟩
  intro w z F p k P A q h C R hw hz hF hwk hn hf he hC hR hl hu u t θ hq hh hp ha B
  obtain ⟨h₁, h₂⟩ := pole_growth hδ hk hR hl hu
  refine ⟨h₁, h₂, ?_⟩
  let s := fun y => ∑ r, ∑ j, ‖F r j y‖ ^ 2
  obtain ⟨ht, ht'⟩ := native_disc_log_sum z p hz hn
  obtain ⟨hv, hv'⟩ := native_disc_row_direction w F p k hw (fun r => hF r k) hwk hf he
  have hst : ∀ᶠ y in 𝓝 p, 0 < s y ∧ 0 < t y ∧ q y = s y / (C * t y ^ d) := by
    obtain ⟨r, j, hj⟩ := hf
    obtain ⟨l, hl'⟩ := hn
    filter_upwards [hq, (hz l).continuousAt.eventually (eventually_ne_nhds hl'),
      (hF r j).continuousAt.eventually (eventually_ne_nhds hj)] with y hy hly hjy
    refine ⟨?_, Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨l, Finset.mem_univ _, ?_⟩, hy⟩
    · refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ⟨r, Finset.mem_univ _, ?_⟩
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩
    · positivity
  obtain ⟨hdc, hdc'⟩ := native_disc_log_ratio s t q p C κ d hC hv ht hst
  refine ⟨hdc, ?_⟩
  intro a hax v
  have h₃ : κ * d * θ v ≤ nativeDiscLevi P p v + a * nativeDiscLevi A p v :=
    pole_margin hs hax hS hc hκ (ht' v) (hp v) (ha v)
  have h₄ : κ * (c₁ * h v) ≤ κ * nativeDiscLevi (Real.log ∘ s) p v :=
    mul_le_mul_of_nonneg_left ((hh v).trans (hv' v)) hk.le
  have h₅ : nativeDiscLevi B p v = κ * (nativeDiscLevi (Real.log ∘ s) p v - d * θ v) :=
    hdc' v
  linarith only [h₃, h₄, h₅]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_strict_pole))

end DifferentialGeometry.PDE.RicciFlow
end
