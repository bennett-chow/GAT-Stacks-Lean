/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Summing an approximate infinitesimal dissipation bound on a slab -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- A continuous local dissipation test integrates against an arbitrary
energy profile. The uniform quadratic error disappears on fine partitions.
Continuity of the energy profile itself is unnecessary. -/
theorem integral_le_sub_of_quadratic_step {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (W A : ℝ → ℝ) (hw : ContinuousOn W (Icc a b))
    (hstep : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v →
      (v - u) * W v ≤ A v - A u + C * (v - u) ^ 2) :
    (∫ x in a..b, W x) ≤ A b-A a := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  by_contra! hbad
  let ε := ((∫ x in a..b, W x) - (A b-A a))/(3*(b-a))
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (mul_pos (by norm_num) (sub_pos.mpr hab'))
  obtain ⟨δ,hδ,hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hw) ε hε
  let ρ := min δ (ε/(C+1))
  have hp : 0 < ρ := lt_min hδ (div_pos hε (by linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/ρ)
  have hn0 : 0 < (n:ℝ) := (div_pos (sub_pos.mpr hab') hp).trans hn
  let d := (b-a)/(n:ℝ)
  have hd : 0 < d := div_pos (sub_pos.mpr hab') hn0
  have hdρ : d < ρ := (div_lt_iff₀ hn0).mpr (by linarith only [(div_lt_iff₀ hp).mp hn])
  have hdδ := hdρ.trans_le (min_le_left ..)
  have hdC : C*d ≤ ε := by
    have h := (lt_div_iff₀ (show 0 < C+1 by linarith)).mp (hdρ.trans_le (min_le_right ..))
    linarith only [h,hd]
  let x := fun k : ℕ => a+(k:ℝ)*d
  have hx0 : x 0 = a := by simp [x]
  have hxn : x n = b := by dsimp [x,d]; field_simp; ring
  have hxk (k : ℕ) : x (k+1) = x k + d := by dsimp [x]; push_cast; ring
  have hxm : Monotone x := fun i j hij => by
    dsimp only [x]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hd.le) _
  have hxi (k : ℕ) (hk : k ≤ n) : x k ∈ Icc a b :=
    ⟨hx0 ▸ hxm (Nat.zero_le k),hxn ▸ hxm hk⟩
  have hint {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) : IntervalIntegrable W volume u v :=
    (hw.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have hind (k : ℕ) (hk : k ≤ n) : (∫ w in a..x k, W w) ≤ A (x k)-A a + 2*ε*(x k-a) := by
    induction k with
    | zero => simp [hx0]
    | succ k ih =>
      let u := x k
      let v := x (k+1)
      have hu := hxi k (Nat.le_of_succ_le hk)
      have hv := hxi (k+1) hk
      have huv : u < v := by change x k < x (k+1); rw [hxk]; linarith
      have hdiff : v-u = d := by change x (k+1)-x k = d; rw [hxk]; ring
      have htest (w : ℝ) (hw' : w ∈ Icc u v) : W w ≤ W v + ε := by
        have hwab : w ∈ Icc a b := ⟨hu.1.trans hw'.1,hw'.2.trans hv.2⟩
        have hwv : dist w v < δ := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hw'.2)]
                                      linarith only [hw'.1,hdiff,hdδ]
        have h := hunif w hwab v hv hwv
        rw [Real.dist_eq] at h
        linarith only [(abs_lt.mp h).2]
      have hbnd := intervalIntegral.integral_mono_on huv.le (hint hu.1 hv.2 huv.le)
        (intervalIntegrable_const (b := v) (a := u)) htest
      rw [intervalIntegral.integral_const,smul_eq_mul] at hbnd
      have hs := hstep _ hu _ hv huv
      have hprev := ih (Nat.le_of_succ_le hk)
      change (∫ w in a..v, W w) ≤ A v-A a + 2*ε*(v-a)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hu.2 hu.1)
        (hint hu.1 hv.2 huv.le)]
      change (∫ w in a..u, W w) ≤ A u-A a + 2*ε*(u-a) at hprev
      have hsmall := mul_le_mul_of_nonneg_right hdC hd.le
      rw [← hdiff] at hsmall
      linarith only [hprev,hs,hbnd,hsmall]
  have hlim := hind n le_rfl
  rw [hxn] at hlim
  have he : ε * (3*(b-a)) = (∫ x in a..b, W x) - (A b-A a) :=
    div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (sub_pos.mpr hab')))
  linarith only [hlim,he,hbad]

end BryantBlueprint.SphericalEnd
