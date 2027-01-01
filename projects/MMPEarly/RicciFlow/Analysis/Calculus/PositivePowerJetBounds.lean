/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Positive real powers from finite jets at one point

For fixed exponent, finite order and positive normalized value bounds, one
constant controls all requested derivatives of the actual real power. Both the
amplitude and the time scale are positive constants frozen during differentiation.
Under a local C^N hypothesis, only a positive value and finite jets at the point
are input; a local
positive germ follows from continuity. In particular no uniform time interval
of positivity or uniform bound over all derivative orders is assumed.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Real

private theorem norm_comp_of_germs {f g : ℝ → ℝ} {x : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    {τ : ℝ} (hτ : 0 < τ) (B M : ℝ)
    (houter : ∀ i ≤ n, ‖iteratedDeriv i g (f x)‖ ≤ B)
    (hinner : ∀ i, 1 ≤ i → i ≤ n → τ ^ i * ‖iteratedDeriv i f x‖ ≤ M) :
    τ ^ n * ‖iteratedDeriv n (g ∘ f) x‖ ≤ n.factorial * B * (max 1 M) ^ n := by
  obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.mp (hg.eventually (by simp))
  have he : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y ∧ f y ∈ V :=
    (hf.eventually (by simp)).and (hf.continuousAt.eventually (hVo.mem_nhds hxV))
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp he
  have hfs : ContDiffOn ℝ n f U := fun y hy => (hUs hy).1.contDiffWithinAt
  have hgs : ContDiffOn ℝ n g V := by
    intro y hy
    have hh : ContDiffAt ℝ n g y := hVs hy
    exact hh.contDiffWithinAt
  let D := max 1 M
  have hD : 1 ≤ D := le_max_left _ _
  have hscaled (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ (D / τ) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hUo hxU,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, div_pow]
    apply (le_div_iff₀ (pow_pos hτ i)).mpr
    calc
      ‖iteratedDeriv i f x‖ * τ ^ i ≤ M := by simpa [mul_comm] using hinner i hi hin
      _ ≤ D := le_max_right _ _
      _ ≤ D ^ i := by simpa using pow_le_pow_right₀ hD hi
  have hb := norm_iteratedFDerivWithin_comp_le hgs hfs (by simp : (n : ℕ∞ω) ≤ n)
    hVo.uniqueDiffOn hUo.uniqueDiffOn (fun y hy => (hUs hy).2) hxU
    (C := B) (D := D / τ)
    (fun i hi => by
      simpa only [iteratedFDerivWithin_of_isOpen i hVo hxV,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv] using houter i hi) hscaled
  rw [iteratedFDerivWithin_of_isOpen n hUo hxU,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hb
  calc
    τ ^ n * ‖iteratedDeriv n (g ∘ f) x‖ ≤
        τ ^ n * (n.factorial * B * (D / τ) ^ n) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hτ.le _)
    _ = n.factorial * B * D ^ n := by
      rw [div_pow]
      field_simp

private theorem rpow_jets_on_compact (α : ℝ) (N : ℕ) {l u : ℝ} (hl : 0 < l) :
    ∃ C ≥ 1, ∀ j ≤ N, ∀ y ∈ Icc l u, ‖iteratedDeriv j (fun z : ℝ => z ^ α) y‖ ≤ C := by
  have hsingle (j : Fin (N + 1)) :
      ∃ C, ∀ y ∈ Icc l u, ‖iteratedDeriv j (fun z : ℝ => z ^ α) y‖ ≤ C := by
    have hc : ContinuousOn (iteratedFDeriv ℝ j (fun z : ℝ => z ^ α)) (Icc l u) := by
      intro y hy
      have hf : ContDiffAt ℝ (j : ℕ) (fun z : ℝ => z ^ α) y :=
        Real.contDiffAt_rpow_const_of_ne (ne_of_gt (hl.trans_le hy.1))
      exact (hf.continuousAt_iteratedFDeriv (by rfl)).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨C, fun y hy => ?_⟩
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC y hy
  choose C hC using hsingle
  let B := (Finset.univ : Finset (Fin (N + 1))).sup' Finset.univ_nonempty C
  refine ⟨max 1 B, le_max_left _ _, fun j hj y hy => ?_⟩
  let k : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hC k y hy).trans ((Finset.le_sup' C (Finset.mem_univ k)).trans (le_max_right 1 B))

/-- Positive two-sided amplitude bounds at one point and actual finite weighted
jets give weighted jets of any fixed real power. The constant is chosen before
the function, point, positive amplitude, positive time scale and inner jet bound.
Order zero imposes no positive-order jet condition. -/
theorem exists_uniform_weighted_iteratedDeriv_rpow_bound (α : ℝ) (N : ℕ) {l u : ℝ} (hl : 0 < l) :
    ∃ C ≥ 1, ∀ {g : ℝ → ℝ} {t : ℝ}, ContDiffAt ℝ N g t →
      ∀ {a τ : ℝ}, 0 < a → 0 < τ → l * a ≤ g t → g t ≤ u * a → ∀ M : ℝ,
        (∀ i, 1 ≤ i → i ≤ N → τ ^ i * ‖iteratedDeriv i g t‖ ≤ a * M) →
        ∀ n ≤ N, τ ^ n * ‖iteratedDeriv n (fun s => (g s) ^ α) t‖ ≤
          a ^ α * (n.factorial * C * (max 1 M) ^ n) := by
  obtain ⟨C, hC, hb⟩ := rpow_jets_on_compact α N (u := u) hl
  refine ⟨C, hC, ?_⟩
  intro g t hg a τ ha hτ hlo hup M hjet n hn
  have hpos : 0 < g t := (mul_pos hl ha).trans_le hlo
  let f : ℝ → ℝ := fun s => a⁻¹ * g s
  have hf : ContDiffAt ℝ n f t :=
    contDiffAt_const.mul (hg.of_le (by exact_mod_cast hn))
  have hvalue : f t ∈ Icc l u := by
    dsimp [f]
    constructor
    · calc
        l = a⁻¹ * (l * a) := by field_simp
        _ ≤ a⁻¹ * g t := mul_le_mul_of_nonneg_left hlo (inv_pos.mpr ha).le
    · calc
        a⁻¹ * g t ≤ a⁻¹ * (u * a) := mul_le_mul_of_nonneg_left hup (inv_pos.mpr ha).le
        _ = u := by field_simp
  have hfpos : 0 < f t := hl.trans_le hvalue.1
  have hi (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      τ ^ i * ‖iteratedDeriv i f t‖ ≤ M := by
    simp only [f, iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)]
    calc
      τ ^ i * (a⁻¹ * ‖iteratedDeriv i g t‖) =
          a⁻¹ * (τ ^ i * ‖iteratedDeriv i g t‖) := by ring
      _ ≤ a⁻¹ * (a * M) :=
        mul_le_mul_of_nonneg_left (hjet i hi (hin.trans hn)) (inv_pos.mpr ha).le
      _ = M := by field_simp
  have h := norm_comp_of_germs n hf (Real.contDiffAt_rpow_const_of_ne hfpos.ne')
    hτ C M (fun i hi => hb i (hi.trans hn) (f t) hvalue) hi
  have he : (fun s => (g s) ^ α) =ᶠ[𝓝 t] (fun s => a ^ α * (f s) ^ α) := by
    filter_upwards [hg.continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
    have hfs : 0 ≤ f s := mul_nonneg (inv_pos.mpr ha).le (le_of_lt hs)
    rw [← Real.mul_rpow ha.le hfs]
    congr 1
    dsimp [f]
    field_simp
  rw [he.iteratedDeriv_eq, iteratedDeriv_const_mul_field, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le α)]
  calc
    τ ^ n * (a ^ α * ‖iteratedDeriv n (fun s => (f s) ^ α) t‖) =
        a ^ α * (τ ^ n * ‖iteratedDeriv n (fun s => (f s) ^ α) t‖) := by ring
    _ ≤ a ^ α * (n.factorial * C * (max 1 M) ^ n) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le α)

end Real
