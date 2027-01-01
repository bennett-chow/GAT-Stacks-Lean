/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Weighted derivative bounds for cutoffs of accumulated histories

An outer scalar function constant on both outer rays has globally bounded jets
through every finite order of differentiability. Composition bounds use only
positive-order jets of the inner function. In particular, no bound on an
accumulated history's value is required. The positive scale is fixed throughout
all differentiations; choosing it to be `q²` gives parabolic time weights.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

/-- A `C^N` scalar function constant on both outer rays has one global bound for
all actual derivatives through order `N`, including the function itself. The
rays may overlap; no nonempty transition interval is required. -/
theorem exists_bound_iteratedDeriv_of_constant_rays (ν : ℝ → ℝ) (N : ℕ)
    (hν : ContDiff ℝ N ν) (a b cLeft cRight : ℝ)
    (hleft : ∀ x ≤ a, ν x = cLeft) (hright : ∀ x, b ≤ x → ν x = cRight) :
    ∃ C ≥ 1, ∀ j ≤ N, ∀ x : ℝ, ‖iteratedDeriv j ν x‖ ≤ C := by
  have hsingle (j : Fin (N + 1)) : ∃ C, ∀ x : ℝ, ‖iteratedDeriv j ν x‖ ≤ C := by
    have hc := hν.continuous_iteratedDeriv j (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc a b))
    refine ⟨max (max C |cLeft|) |cRight|, fun x => ?_⟩
    by_cases hxa : x < a
    · have he : ν =ᶠ[𝓝 x] fun _ => cLeft := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        exact hleft y hy.le
      have h : ‖iteratedDeriv j ν x‖ ≤ |cLeft| := by
        rw [he.iteratedDeriv_eq, iteratedDeriv_const]
        split_ifs <;> simp
      exact h.trans ((le_max_right C |cLeft|).trans (le_max_left _ _))
    by_cases hbx : b < x
    · have he : ν =ᶠ[𝓝 x] fun _ => cRight := by
        filter_upwards [Ioi_mem_nhds hbx] with y hy
        exact hright y hy.le
      have h : ‖iteratedDeriv j ν x‖ ≤ |cRight| := by
        rw [he.iteratedDeriv_eq, iteratedDeriv_const]
        split_ifs <;> simp
      exact h.trans (le_max_right _ _)
    exact (hC x ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩).trans
      ((le_max_left C |cLeft|).trans (le_max_left _ _))
  choose C hC using hsingle
  let B := (Finset.univ : Finset (Fin (N + 1))).sup' Finset.univ_nonempty C
  refine ⟨max 1 B, le_max_left _ _, fun j hj x => ?_⟩
  let k : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hC k x).trans ((Finset.le_sup' C (Finset.mem_univ k)).trans (le_max_right 1 B))

/-- Positive-order weighted derivatives of the inner function control all
weighted composition derivatives through the chosen order. The amplitude can
have either sign. No bound on the value of the inner function is assumed. -/
theorem norm_iteratedDeriv_comp_mul_le_of_weighted_bounds {ν J : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {N n : ℕ} (hn : n ≤ N) (hν : ContDiff ℝ N ν) (hJ : ContDiffOn ℝ N J U)
    {x : ℝ} (hx : x ∈ U) {scale : ℝ} (hscale : 0 < scale) (A B M : ℝ)
    (houter : ∀ i ≤ n, ∀ y : ℝ, ‖iteratedDeriv i ν y‖ ≤ B)
    (hinner : ∀ i, 1 ≤ i → i ≤ n → scale ^ i * ‖iteratedDeriv i J x‖ ≤ M) :
    scale ^ n * ‖iteratedDeriv n (fun t => ν (A * J t)) x‖ ≤
      n.factorial * B * (max 1 (|A| * M)) ^ n := by
  let D := max 1 (|A| * M)
  have hD : 1 ≤ D := le_max_left _ _
  have hscaled (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun t => A * J t) U x‖ ≤ (D / scale) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hU hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs, div_pow]
    apply (le_div_iff₀ (pow_pos hscale i)).mpr
    calc
      |A| * ‖iteratedDeriv i J x‖ * scale ^ i =
          |A| * (scale ^ i * ‖iteratedDeriv i J x‖) := by ring
      _ ≤ |A| * M := mul_le_mul_of_nonneg_left (hinner i hi hin) (abs_nonneg _)
      _ ≤ D := le_max_right _ _
      _ ≤ D ^ i := by simpa using pow_le_pow_right₀ hD hi
  have h := norm_iteratedFDerivWithin_comp_le
    (g := ν) (f := fun t => A * J t) (s := U) (t := univ)
    hν.contDiffOn (contDiffOn_const.mul hJ) (by exact_mod_cast hn)
    uniqueDiffOn_univ hU.uniqueDiffOn (fun _ _ => mem_univ _) hx
    (C := B) (D := D / scale)
    (fun i hi => by
      simpa only [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        houter i hi (A * J x)) hscaled
  rw [iteratedFDerivWithin_of_isOpen n hU hx,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  calc
    scale ^ n * ‖iteratedDeriv n (fun t => ν (A * J t)) x‖ ≤
        scale ^ n * (n.factorial * B * (D / scale) ^ n) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hscale.le _)
    _ = n.factorial * B * D ^ n := by
      rw [div_pow]
      field_simp

/-- For a fixed finite order and an outer function constant on two rays, one
constant works for every inner history, open domain, point, positive frozen
scale, amplitude, and positive-order jet bound. Order zero uses boundedness of
the outer function and imposes no jet or value bound on the inner history. -/
theorem exists_uniform_weighted_comp_bound_of_constant_rays (ν : ℝ → ℝ) (N : ℕ)
    (hν : ContDiff ℝ N ν) (a b cLeft cRight : ℝ)
    (hleft : ∀ x ≤ a, ν x = cLeft) (hright : ∀ x, b ≤ x → ν x = cRight) :
    ∃ C ≥ 1, ∀ {J : ℝ → ℝ} {U : Set ℝ}, IsOpen U → ContDiffOn ℝ N J U →
      ∀ {x : ℝ}, x ∈ U → ∀ {scale : ℝ}, 0 < scale → ∀ A M : ℝ,
        (∀ i, 1 ≤ i → i ≤ N → scale ^ i * ‖iteratedDeriv i J x‖ ≤ M) →
        ∀ n ≤ N, scale ^ n * ‖iteratedDeriv n (fun t => ν (A * J t)) x‖ ≤
          n.factorial * C * (max 1 (|A| * M)) ^ n := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_bound_iteratedDeriv_of_constant_rays ν N hν a b cLeft cRight hleft hright
  refine ⟨C, hC, ?_⟩
  intro J U hU hJ x hx scale hscale A M hinner n hn
  exact norm_iteratedDeriv_comp_mul_le_of_weighted_bounds hU hn hν hJ hx hscale A C M
    (fun i hi y => hbound i (hi.trans hn) y)
    (fun i hi hin => hinner i hi (hin.trans hn))
