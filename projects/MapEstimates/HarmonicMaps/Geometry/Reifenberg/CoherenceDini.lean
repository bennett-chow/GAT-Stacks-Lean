/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.CoherenceContinuity
import HarmonicMaps.MeasureTheory.GeometricShells

/-!
# Geometric sums of original coherence errors

Clipping-aware shell comparison controls extended Dini integrals at arbitrary
upper endpoints, including cutoff zero. The ordinary positive-lower-endpoint
specialization retains window thirteen and upper endpoint two. Actual samples
with two possible outer shells and a bounded omitted positive tail support the
same-map local restart. Source: Chapter6 `eq: 6pt22 05042025` and working v72
`l:reifenberg:coherence_positive_tail`, `p:reifenberg:local_restart_distortion`.
-/
open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

private theorem coherenceError_eight_le_thirteen_on_shell
    (hδ : (δ : ℝ) ≤ 1 / 16) {x : E} {t ρ r : ℝ}
    (hx : x ∈ ball (0 : E) 1) (ht : 0 < t) (hc : c x ≤ 2 * t)
    (hρ : ρ ∈ Icc (2 * t) (3 * t)) (hr : r ∈ Icc (2 * t) (3 * t)) :
    Reifenberg.coherenceError (ball 0 1) c L x ρ ((10 : ℝ) ^ 8) ≤
      (8 : ℝ≥0∞) ^ 5 *
        Reifenberg.coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13) := by
  let e (j : ℕ) (u : ℝ) : ℝ≥0∞ :=
    Reifenberg.coherenceError (ball 0 1) c L x u ((10 : ℝ) ^ j)
  have hr0 : 0 < r := by linarith [hr.1]
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hcr : c x ≤ r := hc.trans hr.1
  have hcρ : c x ≤ ρ := hc.trans hρ.1
  have hfirst : e 8 ρ ≤ 8 * e 9 r := by
    have h := hF.coherenceError_le_of_nearby hδ hx hx hρ0 hcρ hcr
      (by simp only [dist_self]; positivity)
      (by linarith [hρ.2, hr.1]) (by linarith [hr.2, hρ.1])
      (A := (10 : ℝ) ^ 8) (by norm_num) (by norm_num)
    simpa only [e, show (10 : ℝ) * 10 ^ 8 = 10 ^ 9 by norm_num] using h
  have hstep (j : ℕ) (hjlo : 1 ≤ j) (hjhi : j ≤ 12) :
      e j r ≤ 8 * e (j + 1) r := by
    have hA : (10 : ℝ) ≤ 10 ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hjlo
    have hAmax : (10 : ℝ) * 10 ^ j ≤ 10 ^ 13 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by omega)
    have h := hF.coherenceError_le_of_nearby hδ hx hx hr0 hcr hcr
      (by simp only [dist_self]; positivity) (by linarith) (by linarith) hA hAmax
    simpa only [e, ← pow_succ'] using h
  change e 8 ρ ≤ (8 : ℝ≥0∞) ^ 5 * e 13 r
  calc
    e 8 ρ ≤ 8 * e 9 r := hfirst
    _ ≤ 8 * (8 * e 10 r) := mul_le_mul_right (hstep 9 (by norm_num) (by norm_num)) 8
    _ ≤ 8 * (8 * (8 * e 11 r)) :=
      mul_le_mul_right (mul_le_mul_right (hstep 10 (by norm_num) (by norm_num)) 8) 8
    _ ≤ 8 * (8 * (8 * (8 * e 12 r))) :=
      mul_le_mul_right (mul_le_mul_right
        (mul_le_mul_right (hstep 11 (by norm_num) (by norm_num)) 8) 8) 8
    _ ≤ 8 * (8 * (8 * (8 * (8 * e 13 r)))) :=
      mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
        (mul_le_mul_right (hstep 12 (by norm_num) (by norm_num)) 8) 8) 8) 8
    _ = (8 : ℝ≥0∞) ^ 5 * e 13 r := by ring

/-- Original squared coherence errors sampled in construction shells are
controlled by the extended Dini integral on the actual containing interval.
The upper endpoint is arbitrary; no integrability or finiteness is assumed. -/
theorem log_mul_sum_sq_coherenceError_le_lintegral
    (hδ : (δ : ℝ) ≤ 1 / 16) {x : E} {d R : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hcd : c x ≤ d)
    (s : Finset ℕ) (ρ : ℕ → ℝ)
    (hscale : ∀ n ∈ s, d ≤ 2 * (2 * (1 / 1000 : ℝ) ^ n))
    (hupper : ∀ n ∈ s, 3 * (2 * (1 / 1000 : ℝ) ^ n) ≤ R)
    (hρ : ∀ n ∈ s, ρ n ∈
      Icc (2 * (2 * (1 / 1000 : ℝ) ^ n)) (3 * (2 * (1 / 1000 : ℝ) ^ n))) :
    ENNReal.ofReal (Real.log (3 / 2 : ℝ)) *
        (∑ n ∈ s, Reifenberg.coherenceError (ball 0 1) c L x
          (ρ n) ((10 : ℝ) ^ 8) ^ 2) ≤
      (8 : ℝ≥0∞) ^ 10 * ∫⁻ r in Icc d R,
        Reifenberg.coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) := by
  have hbound (n : ℕ) (hn : n ∈ s) (r : ℝ)
      (hr : r ∈ Icc (2 * (2 * (1 / 1000 : ℝ) ^ n))
        (3 * (2 * (1 / 1000 : ℝ) ^ n))) :
      Reifenberg.coherenceError (ball 0 1) c L x (ρ n) ((10 : ℝ) ^ 8) ^ 2 ≤
        (8 : ℝ≥0∞) ^ 10 *
          Reifenberg.coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13) ^ 2 := by
    have h := hF.coherenceError_eight_le_thirteen_on_shell hδ hx
      (by positivity : 0 < 2 * (1 / 1000 : ℝ) ^ n)
      (hcd.trans (hscale n hn)) (hρ n hn) hr
    have hp := pow_le_pow_left₀ zero_le h 2
    simpa only [mul_pow, ← pow_mul] using hp
  have hsum := log_mul_sum_le_lintegral_of_geometric_shells
    (a := 2) (b := 3) (q := 1 / 1000) (T := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
    (fun n => Reifenberg.coherenceError (ball 0 1) c L x (ρ n) ((10 : ℝ) ^ 8) ^ 2)
    (fun r => (8 : ℝ≥0∞) ^ 10 *
      Reifenberg.coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13) ^ 2)
    hscale hupper hbound
  rw [lintegral_const_mul' _ _ (by finiteness)] at hsum
  exact hsum

/-- Squared original coherence errors sampled in disjoint construction-scale
shells are controlled by the ordinary original-window Dini integral. The
positive lower endpoint may equal the stopping scale or a shell endpoint.
No measurability, integrability, or integral domination is a caller premise. -/
theorem sum_sq_coherenceError_le_integral
    (hδ : (δ : ℝ) ≤ 1 / 16) {x : E} {d : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hd : 0 < d) (hcd : c x ≤ d)
    (s : Finset ℕ) (ρ : ℕ → ℝ)
    (hstage : ∀ n ∈ s, 1 ≤ n)
    (hscale : ∀ n ∈ s, d ≤ 2 * (2 * (1 / 1000 : ℝ) ^ n))
    (hρ : ∀ n ∈ s, ρ n ∈
      Icc (2 * (2 * (1 / 1000 : ℝ) ^ n)) (3 * (2 * (1 / 1000 : ℝ) ^ n))) :
    (∑ n ∈ s, (Reifenberg.coherenceError (ball 0 1) c L x (ρ n) ((10 : ℝ) ^ 8)).toReal ^ 2) ≤
      (8 ^ 10 / Real.log (3 / 2 : ℝ)) *
        ∫ r in Icc d 2,
          (Reifenberg.coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13)).toReal ^ 2 / r := by
  have hδ4 : (δ : ℝ) ≤ 1 / 4 := by linarith
  have hupper (n : ℕ) (hn : n ∈ s) :
      3 * (2 * (1 / 1000 : ℝ) ^ n) ≤ 2 := by
    have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 1000 : ℝ))
      (by norm_num : (1 / 1000 : ℝ) ≤ 1) (hstage n hn)
    norm_num only [pow_one] at hp
    linarith
  have hsum := hF.log_mul_sum_sq_coherenceError_le_lintegral hδ hx hcd
    s ρ hscale hupper hρ
  rw [hF.lintegral_sq_coherenceError_eq_ofReal_integral hδ4 hx
    (by norm_num) (by norm_num) hd hcd] at hsum
  have hfinite (n : ℕ) (hn : n ∈ s) :
      Reifenberg.coherenceError (ball 0 1) c L x (ρ n) ((10 : ℝ) ^ 8) ^ 2 ≠ ∞ := by
    apply ENNReal.pow_ne_top
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hF.coherenceError_le hδ4 hx (hd.trans_le ((hscale n hn).trans (hρ n hn).1))
        (hcd.trans ((hscale n hn).trans (hρ n hn).1)) (by norm_num) (by norm_num))
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hI : 0 ≤ ∫ r in Icc d 2,
      (Reifenberg.coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13)).toReal ^ 2 / r :=
    setIntegral_nonneg measurableSet_Icc fun r hr =>
      div_nonneg (sq_nonneg _) (hd.le.trans hr.1)
  have hreal := ENNReal.toReal_mono (by finiteness) hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlog.le,
    ENNReal.toReal_sum hfinite, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hI] at hreal
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal
  calc
    (∑ n ∈ s, (Reifenberg.coherenceError (ball 0 1) c L x (ρ n) ((10 : ℝ) ^ 8)).toReal ^ 2) ≤
        (8 ^ 10 * ∫ r in Icc d 2,
          (Reifenberg.coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13)).toReal ^ 2 / r) /
            Real.log (3 / 2 : ℝ) := (le_div_iff₀ hlog).mpr (by nlinarith [hreal])
    _ = _ := by ring

end IsReifenbergSubspaceFamily
end

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace IsReifenbergSubspaceFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- Actual construction-scale coherence samples are bounded by the local
extended Dini level and two uniformly controlled exceptional samples. -/
theorem sum_sq_coherenceError_samples_le_of_lintegral_le
    (hδ : (δ : ℝ) ≤ 1 / 16) {x : E} (hx : x ∈ ball (0 : E) 1)
    (m N : ℕ) {R : ℝ} (B : ℝ≥0)
    (hcut : ∀ j ∈ Finset.Ico m N,
      c x ≤ 2 * (2 * (1 / 1000 : ℝ) ^ j))
    (hupper : 3 * (2 * (1 / 1000 : ℝ) ^ (m + 2)) ≤ R)
    (hlevel : (∫⁻ s in Icc (c x) R,
      Reifenberg.coherenceError (ball 0 1) c L x s ((10 : ℝ) ^ 13) ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B) :
    (∑ j ∈ Finset.Ico m N,
      (Reifenberg.coherenceError (ball 0 1) c L x
        (2 * (2 * (1 / 1000 : ℝ) ^ j)) ((10 : ℝ) ^ 8)).toReal ^ 2) ≤
      32 * (δ : ℝ) ^ 2 + (8 ^ 10 / Real.log (3 / 2 : ℝ)) * (B : ℝ) := by
  classical
  let s := Finset.Ico m N
  let early := s.filter (fun j => j < m + 2)
  let late := s.filter (fun j => m + 2 ≤ j)
  let ρ : ℕ → ℝ := fun j => 2 * (2 * (1 / 1000 : ℝ) ^ j)
  let e : ℕ → ℝ≥0∞ := fun j =>
    Reifenberg.coherenceError (ball 0 1) c L x (ρ j) ((10 : ℝ) ^ 8)
  have hδ4 : (δ : ℝ) ≤ 1 / 4 := hδ.trans (by norm_num)
  have he (j : ℕ) (hj : j ∈ s) : e j ≤ ENNReal.ofReal (4 * (δ : ℝ)) := by
    exact hF.coherenceError_le hδ4 hx (by dsimp only [ρ]; positivity)
      (hcut j hj) (by norm_num) (by norm_num)
  have hfinite (j : ℕ) (hj : j ∈ s) : e j ^ 2 ≠ ∞ := by
    apply ENNReal.pow_ne_top
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he j hj)
  have hterm (j : ℕ) (hj : j ∈ s) : (e j).toReal ^ 2 ≤ 16 * (δ : ℝ) ^ 2 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he j hj)
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at hh
    nlinarith only [hh, ENNReal.toReal_nonneg (a := e j), δ.coe_nonneg]
  have hearlysub : early ⊆ Finset.Ico m (m + 2) := by
    intro j hj
    obtain ⟨hjs, hjlt⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hjs).1, hjlt⟩
  have hcard : early.card ≤ 2 := by
    simpa using Finset.card_le_card hearlysub
  have hearly : (∑ j ∈ early, (e j).toReal ^ 2) ≤ 32 * (δ : ℝ) ^ 2 := by
    calc
      (∑ j ∈ early, (e j).toReal ^ 2) ≤ ∑ _j ∈ early, 16 * (δ : ℝ) ^ 2 :=
        Finset.sum_le_sum fun j hj => hterm j (Finset.mem_filter.mp hj).1
      _ = (early.card : ℝ) * (16 * (δ : ℝ) ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (16 * (δ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 32 * (δ : ℝ) ^ 2 := by ring
  have hlatecut (j : ℕ) (hj : j ∈ late) :
      c x ≤ 2 * (2 * (1 / 1000 : ℝ) ^ j) :=
    hcut j (Finset.mem_filter.mp hj).1
  have hlateupper (j : ℕ) (hj : j ∈ late) :
      3 * (2 * (1 / 1000 : ℝ) ^ j) ≤ R := by
    have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 1000 : ℝ))
      (by norm_num : (1 / 1000 : ℝ) ≤ 1) (Finset.mem_filter.mp hj).2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
      (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num : (0 : ℝ) ≤ 3)).trans hupper
  have hρ (j : ℕ) : ρ j ∈
      Icc (2 * (2 * (1 / 1000 : ℝ) ^ j)) (3 * (2 * (1 / 1000 : ℝ) ^ j)) := by
    refine ⟨le_rfl, ?_⟩
    have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) j
    dsimp only [ρ]
    linarith
  have hsum := hF.log_mul_sum_sq_coherenceError_le_lintegral hδ hx le_rfl
    late ρ hlatecut hlateupper (fun j _hj => hρ j)
  have hsumB : ENNReal.ofReal (Real.log (3 / 2 : ℝ)) *
      (∑ j ∈ late, e j ^ 2) ≤ (8 : ℝ≥0∞) ^ 10 * (B : ℝ≥0∞) := by
    exact hsum.trans (mul_le_mul' le_rfl hlevel)
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hreal := ENNReal.toReal_mono (by finiteness) hsumB
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlog.le,
    ENNReal.toReal_sum (fun j hj => hfinite j (Finset.mem_filter.mp hj).1),
    ENNReal.toReal_mul] at hreal
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.coe_toReal] at hreal
  have hlate : (∑ j ∈ late, (e j).toReal ^ 2) ≤
      (8 ^ 10 / Real.log (3 / 2 : ℝ)) * (B : ℝ) := by
    calc
      (∑ j ∈ late, (e j).toReal ^ 2) ≤ (8 ^ 10 * (B : ℝ)) /
          Real.log (3 / 2 : ℝ) := (le_div_iff₀ hlog).mpr (by nlinarith only [hreal])
      _ = _ := by ring
  have hsplit : (∑ j ∈ early, (e j).toReal ^ 2) +
      (∑ j ∈ late, (e j).toReal ^ 2) = ∑ j ∈ s, (e j).toReal ^ 2 := by
    simpa only [early, late, not_lt] using
      Finset.sum_filter_add_sum_filter_not s (fun j => j < m + 2)
        (fun j => (e j).toReal ^ 2)
  change (∑ j ∈ s, (e j).toReal ^ 2) ≤ _
  rw [← hsplit]
  exact add_le_add hearly hlate

end IsReifenbergSubspaceFamily
end

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- The omitted positive tail costs at most 16δ²log(2/R). This is an extended
integral inequality, valid even if the local integral diverges at zero. -/
theorem lintegral_sq_coherenceError_le_local_add_log_tail
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A R : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hR : 0 < R) (hR2 : R ≤ 2) :
    (∫⁻ s in Icc (c x) 2, Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
    (∫⁻ s in Icc (c x) R, Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) +
        ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log (2 / R)) := by
  let μ := volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)
  let f : ℝ → ℝ≥0∞ := fun s =>
    Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
  have hsub : Icc (c x) 2 ⊆ Icc (c x) R ∪ Icc (max (c x) R) 2 := by
    intro s hs
    by_cases hsR : s ≤ R
    · exact Or.inl ⟨hs.1, hsR⟩
    · exact Or.inr ⟨max_le hs.1 (le_of_not_ge hsR), hs.2⟩
  have hbound (s : ℝ) (hs : s ∈ Icc (max (c x) R) 2) :
      f s ≤ ENNReal.ofReal (16 * (δ : ℝ) ^ 2) := by
    have he := hF.coherenceError_le hδ hx
      (hR.trans_le ((le_max_right _ _).trans hs.1))
      ((le_max_left _ _).trans hs.1) hA hAmax
    have hh := pow_le_pow_left₀ zero_le he 2
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 4 * (δ : ℝ))] at hh
    apply hh.trans_eq
    congr 1
    ring
  have htail : (∫⁻ s in Icc (max (c x) R) 2, f s ∂μ) ≤
      ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log (2 / R)) := by
    calc
      (∫⁻ s in Icc (max (c x) R) 2, f s ∂μ) ≤
          ∫⁻ _s in Icc (max (c x) R) 2, ENNReal.ofReal (16 * (δ : ℝ) ^ 2) ∂μ :=
        setLIntegral_mono' measurableSet_Icc hbound
      _ = ENNReal.ofReal (16 * (δ : ℝ) ^ 2) * μ (Icc (max (c x) R) 2) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (16 * (δ : ℝ) ^ 2) * μ (Icc R 2) := by
        exact mul_le_mul_right
          (measure_mono (Icc_subset_Icc (le_max_right (c x) R) le_rfl)) _
      _ = ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log (2 / R)) := by
        rw [show μ (Icc R 2) = ENNReal.ofReal (Real.log (2 / R)) from
          volume_withDensity_inv_Icc hR hR2,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * (δ : ℝ) ^ 2)]
  exact ((lintegral_mono_set hsub (f := f) (μ := μ)).trans
    (lintegral_union_le _ _ _)).trans (add_le_add le_rfl htail)

end IsReifenbergSubspaceFamily
end

/-! Zero-error endpoint for the same extended integral. Source: working
revision2026-10-26-v75, Chapter6, `rm:reifenberg:zero_error_volume`. -/

noncomputable section

namespace IsReifenbergSubspaceFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k 0 c L)

include hF

/-- Zero family error forces every actual weighted square-coherence integral
to vanish. The upper endpoint is arbitrary, and the cutoff may be zero. -/
theorem lintegral_sq_coherenceError_eq_zero_of_zero_error
    {x : E} (hx : x ∈ ball (0 : E) 1)
    {A R : ℝ} (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) :
    (∫⁻ s in Icc (c x) R,
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) = 0 := by
  have hwm : Measurable (fun s : ℝ => ENNReal.ofReal s⁻¹) := by fun_prop
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hwm
    _ measurableSet_Icc (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setLIntegral_eq_zero measurableSet_Icc
  intro s hs
  change ENNReal.ofReal s⁻¹ *
    Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2 = 0
  by_cases hspos : 0 < s
  · have hE : Reifenberg.coherenceError (ball 0 1) c L x s A = 0 := by
      apply le_antisymm ?_ zero_le
      simpa using hF.coherenceError_le (by norm_num) hx hspos hs.1 hA hAmax
    simp only [hE, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · rw [ENNReal.ofReal_of_nonpos (inv_nonpos.mpr (le_of_not_gt hspos)), zero_mul]

end IsReifenbergSubspaceFamily

end
