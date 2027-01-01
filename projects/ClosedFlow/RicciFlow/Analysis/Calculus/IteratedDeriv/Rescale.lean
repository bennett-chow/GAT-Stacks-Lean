/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Iterated within derivatives under rescaling between two domains
-/

/-
The first theorem adapts Mathlib's `iteratedDerivWithin_comp_const_smul`.
That adapted material retains its Apache 2.0 license (Mathlib/LICENSE).
Copyright (c) 2023 Chris Birkbeck. Original authors: Chris Birkbeck,
Ruben Van de Velde. The original-work notice above does not override that license.
-/

theorem iteratedDerivWithin_comp_const_smul_mapsTo
    {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ} {x c : 𝕜} {s t : Set 𝕜} {f : 𝕜 → F}
    (hx : x ∈ s) (hs : UniqueDiffOn 𝕜 s) (ht : UniqueDiffOn 𝕜 t)
    (hf : ContDiffOn 𝕜 n f t) (hmap : Set.MapsTo (c * ·) s t) :
    iteratedDerivWithin n (fun y => f (c * y)) s x =
      c ^ n • iteratedDerivWithin n f t (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hcx : c * x ∈ t := hmap hx
    have h₀ : s.EqOn
        (iteratedDerivWithin n (fun y ↦ f (c * y)) s)
        (fun y => c ^ n • iteratedDerivWithin n f t (c * y)) :=
      fun y hy => ih hy hf.of_succ
    have h₁ : DifferentiableWithinAt 𝕜 (iteratedDerivWithin n f t) t (c * x) :=
      hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr n.lt_succ_self) ht _ hcx
    have h₂ : DifferentiableWithinAt 𝕜
        (fun y => iteratedDerivWithin n f t (c * y)) s x := by
      rw [← Function.comp_def]
      exact DifferentiableWithinAt.comp x h₁ (by fun_prop) hmap
    rw [iteratedDerivWithin_succ, derivWithin_congr h₀ (ih hx hf.of_succ),
      derivWithin_fun_const_smul (c ^ n) h₂, iteratedDerivWithin_succ,
      ← Function.comp_def, derivWithin.scomp x h₁ (by fun_prop) hmap,
      derivWithin_const_mul _ differentiableWithinAt_id,
      derivWithin_id' _ _ (hs _ hx), smul_smul, mul_one, pow_succ]

theorem iteratedDerivWithin_rescale_Icc
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ℝ → F} {h H x : ℝ}
    (hH : 0 < H) (hh : 0 ≤ h) (hhH : h ≤ H)
    (hf : ContDiffOn ℝ n f (Set.Icc 0 H)) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin n (fun y => f (h * y)) (Set.Icc 0 1) x =
      h ^ n • iteratedDerivWithin n f (Set.Icc 0 H) (h * x) := by
  apply iteratedDerivWithin_comp_const_smul_mapsTo hx
    (uniqueDiffOn_Icc zero_lt_one) (uniqueDiffOn_Icc hH) hf
  intro y hy
  exact ⟨mul_nonneg hh hy.1, (mul_le_mul_of_nonneg_left hy.2 hh).trans (by simpa)⟩

theorem iteratedDerivWithin_rescale_past_Icc
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ℝ → F} {h H x : ℝ}
    (hH : 0 < H) (hh : 0 ≤ h) (hhH : h ≤ H)
    (hf : ContDiffOn ℝ n f (Set.Icc (-H) 0)) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin n (fun y => f (-h * y)) (Set.Icc 0 1) x =
      (-h) ^ n • iteratedDerivWithin n f (Set.Icc (-H) 0) (-h * x) := by
  apply iteratedDerivWithin_comp_const_smul_mapsTo hx
    (uniqueDiffOn_Icc zero_lt_one) (uniqueDiffOn_Icc (neg_neg_of_pos hH)) hf
  intro y hy
  constructor
  · calc
      -H ≤ -h := neg_le_neg hhH
      _ = -h * 1 := (mul_one _).symm
      _ ≤ -h * y := mul_le_mul_of_nonpos_left hy.2 (neg_nonpos.mpr hh)
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) hy.1
