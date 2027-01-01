/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.PositivePowerJetBounds
import RicciFlow.Analysis.Calculus.CutoffJetBounds
import RicciFlow.Analysis.Calculus.WeightedDerivBounds

/-! # Finite jets of cutoffs of positive-denominator ratios

For the actual expression `ν (a * r / H)`, lower value bounds and positive-order
jets of the original scalar inputs suffice. The ratio itself may be unbounded.
On the closed transition interval its value controls the amplitude factor in
Leibniz's rule; outside that interval continuity gives an actual constant germ.
All constants concern one finite order and are chosen before the inputs and
frozen scales. No geometric producer or uniform bound over all orders is claimed.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

private theorem ratio_bound_relative (ν : ℝ → ℝ) (N : ℕ)
    (hν : ContDiff ℝ N ν) (L U cLeft cRight Mr MH : ℝ)
    (hleft : ∀ x ≤ L, ν x = cLeft) (hright : ∀ x, U ≤ x → ν x = cRight) :
    ∃ B ≥ 1, ∀ {r H : ℝ → ℝ} {t : ℝ}, ContDiffAt ℝ N r t →
      ContDiffAt ℝ N H t → 0 < r t → 0 < H t → ∀ {τ : ℝ}, 0 < τ →
      (∀ i, 1 ≤ i → i ≤ N → τ ^ i * ‖iteratedDeriv i r t‖ ≤ r t * Mr) →
      (∀ i, 1 ≤ i → i ≤ N → τ ^ i * ‖iteratedDeriv i H t‖ ≤ H t * MH) →
      ∀ a : ℝ, ∀ n ≤ N,
        τ ^ n * ‖iteratedDeriv n (fun s => ν (a * r s / H s)) t‖ ≤ B := by
  obtain ⟨C, hC, houter⟩ :=
    exists_bound_iteratedDeriv_of_constant_rays ν N hν L U cLeft cRight hleft hright
  obtain ⟨K, hK, hpow⟩ :=
    Real.exists_uniform_weighted_iteratedDeriv_rpow_bound (-1) N (l := 1) (u := 1) (by norm_num)
  let Dr := max 1 Mr
  let Dh := max 1 MH
  let Ki : ℝ := N.factorial * K * Dh ^ N
  let Z := max |L| |U|
  let M := Z * 2 ^ N * Dr * Ki
  let B : ℝ := N.factorial * C * (max 1 M) ^ N
  have hDr : 1 ≤ Dr := le_max_left _ _
  have hDh : 1 ≤ Dh := le_max_left _ _
  have hC0 : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans hK
  have hKi : 0 ≤ Ki := by positivity
  have hZ : 0 ≤ Z := (abs_nonneg L).trans (le_max_left _ _)
  have hM : 0 ≤ M := by positivity
  have hBC : C ≤ B := by
    calc
      C = 1 * C * 1 := by ring
      _ ≤ (N.factorial : ℝ) * C * (max 1 M) ^ N := by
        gcongr
        · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
        · exact one_le_pow₀ (le_max_left 1 M)
  refine ⟨B, hC.trans hBC, ?_⟩
  intro r H t hr hH hr0 hH0 τ hτ hrjet hHjet a n hn
  let z : ℝ → ℝ := fun s => a * r s / H s
  have hz : ContDiffAt ℝ N z t := (contDiffAt_const.mul hr).div hH hH0.ne'
  by_cases hn0 : n = 0
  · subst n
    simpa only [pow_zero, iteratedDeriv_zero, one_mul] using
      (houter 0 (Nat.zero_le N) (z t)).trans hBC
  by_cases hlow : z t < L
  · have he : (fun s => ν (z s)) =ᶠ[𝓝 t] fun _ => cLeft := by
      filter_upwards [hz.continuousAt.eventually (Iio_mem_nhds hlow)] with s hs
      exact hleft _ hs.le
    change τ ^ n * ‖iteratedDeriv n (fun s => ν (z s)) t‖ ≤ B
    rw [he.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right_iff.mpr (fun h => (hn0 h).elim)]
    simpa using (le_trans (by norm_num : (0 : ℝ) ≤ 1) (hC.trans hBC))
  by_cases hhigh : U < z t
  · have he : (fun s => ν (z s)) =ᶠ[𝓝 t] fun _ => cRight := by
      filter_upwards [hz.continuousAt.eventually (Ioi_mem_nhds hhigh)] with s hs
      exact hright _ hs.le
    change τ ^ n * ‖iteratedDeriv n (fun s => ν (z s)) t‖ ≤ B
    rw [he.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right_iff.mpr (fun h => (hn0 h).elim)]
    simpa using (le_trans (by norm_num : (0 : ℝ) ≤ 1) (hC.trans hBC))
  have hzabs : |z t| ≤ Z := by
    apply abs_le.mpr
    constructor
    · exact (neg_le_neg (le_max_left |L| |U|)).trans ((neg_abs_le L).trans (le_of_not_gt hlow))
    · exact (le_of_not_gt hhigh).trans ((le_abs_self U).trans (le_max_right _ _))
  have hrall (i : ℕ) (hi : i ≤ N) : τ ^ i * ‖iteratedDeriv i r t‖ ≤ r t * Dr := by
    by_cases hi0 : i = 0
    · subst i
      simpa only [pow_zero, iteratedDeriv_zero, one_mul, mul_one, Real.norm_of_nonneg hr0.le]
        using mul_le_mul_of_nonneg_left hDr hr0.le
    · exact (hrjet i (Nat.one_le_iff_ne_zero.mpr hi0) hi).trans
        (mul_le_mul_of_nonneg_left (le_max_right 1 Mr) hr0.le)
  have hiall (i : ℕ) (hi : i ≤ N) :
      τ ^ i * ‖iteratedDeriv i (fun s => (H s)⁻¹) t‖ ≤ (H t)⁻¹ * Ki := by
    have hh := hpow hH hH0 hτ (by simp) (by simp) MH hHjet i hi
    simp only [Real.rpow_neg_one] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hH0).le
    dsimp [Ki, Dh]
    gcongr
  have hzjet (i : ℕ) (hi : i ≤ N) : τ ^ i * ‖iteratedDeriv i z t‖ ≤ M := by
    have hp := norm_iteratedDeriv_mul_le_of_weighted_bounds i (hr.of_le (by exact_mod_cast hi))
      ((hH.inv hH0.ne').of_le (by exact_mod_cast hi)) hτ
      (fun j hj => hrall j (hj.trans hi)) (fun j hj => hiall j (hj.trans hi))
    have he : z = fun s => a * (r s * (H s)⁻¹) := by funext s; simp [z, div_eq_mul_inv, mul_assoc]
    rw [he, iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs]
    calc
      τ ^ i * (|a| * ‖iteratedDeriv i (fun s => r s * (H s)⁻¹) t‖) =
          |a| * (τ ^ i * ‖iteratedDeriv i (fun s => r s * (H s)⁻¹) t‖) := by ring
      _ ≤ |a| * (2 ^ i * (r t * Dr) * ((H t)⁻¹ * Ki)) :=
        mul_le_mul_of_nonneg_left hp (abs_nonneg a)
      _ = |z t| * 2 ^ i * Dr * Ki := by
        simp only [z, div_eq_mul_inv, abs_mul, abs_of_pos hr0,
          abs_of_pos (inv_pos.mpr hH0)]
        ring
      _ ≤ Z * 2 ^ N * Dr * Ki := by
        gcongr
        norm_num
  obtain ⟨V, hVs, hVo, htV⟩ := mem_nhds_iff.mp (hz.eventually (by simp))
  have hzV : ContDiffOn ℝ N z V := by
    intro y hy
    have hyz : ContDiffAt ℝ N z y := hVs hy
    exact hyz.contDiffWithinAt
  have hb := norm_iteratedDeriv_comp_mul_le_of_weighted_bounds hVo hn hν hzV htV hτ
    1 C M (fun i hi y => houter i (hi.trans hn) y) (fun i _ hi => hzjet i (hi.trans hn))
  simp only [abs_one, one_mul] at hb
  apply hb.trans
  dsimp [B]
  gcongr
  exact le_max_left 1 M

/-- A cutoff constant on its two outer rays has uniformly bounded finite jets
when applied to an actual ratio. The constant is chosen before the two scalar
functions, point, positive frozen spatial and time scales, and real amplitude.
Only positive-order jets of the original inputs are bounded, and their values
have lower bounds. No upper value bound or global ratio bound is assumed.
The differentiability hypotheses are genuine local `C^N` germs; order zero
requires continuity and imposes no positive-order derivative condition. -/
theorem exists_uniform_weighted_ratio_cutoff_bound (ν : ℝ → ℝ) (N : ℕ)
    (hν : ContDiff ℝ N ν) (L U cLeft cRight c Mr MH : ℝ)
    (hc : 0 < c) (hMr : 0 ≤ Mr) (hMH : 0 ≤ MH)
    (hleft : ∀ x ≤ L, ν x = cLeft) (hright : ∀ x, U ≤ x → ν x = cRight) :
    ∃ B ≥ 1, ∀ {r H : ℝ → ℝ} {t : ℝ}, ContDiffAt ℝ N r t →
      ContDiffAt ℝ N H t → ∀ {q τ : ℝ}, 0 < q → 0 < τ → q ≤ r t → c * q ≤ H t →
      (∀ i, 1 ≤ i → i ≤ N → τ ^ i * ‖iteratedDeriv i r t‖ ≤ q * Mr) →
      (∀ i, 1 ≤ i → i ≤ N → τ ^ i * ‖iteratedDeriv i H t‖ ≤ q * MH) →
      ∀ a : ℝ, ∀ n ≤ N,
        τ ^ n * ‖iteratedDeriv n (fun s => ν (a * r s / H s)) t‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := ratio_bound_relative ν N hν L U cLeft cRight Mr (MH / c) hleft hright
  refine ⟨B, hB, ?_⟩
  intro r H t hr hH q τ hq hτ hqr hqH hrjet hHjet
  apply hb hr hH (hq.trans_le hqr) ((mul_pos hc hq).trans_le hqH) hτ
  · intro i hi hin
    exact (hrjet i hi hin).trans (mul_le_mul_of_nonneg_right hqr hMr)
  · intro i hi hin
    apply (hHjet i hi hin).trans
    calc
      q * MH = (c * q) * (MH / c) := by field_simp
      _ ≤ H t * (MH / c) := mul_le_mul_of_nonneg_right hqH (div_nonneg hMH hc.le)
