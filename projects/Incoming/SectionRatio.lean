/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import Mathlib

/-! # Comparing the two adapted volumes by generating sections

Use the same rational anticanonical sections on the two models. On
the common open a coordinate coefficient and the common base twist
contribute one weight to both squared norms. The squared norm of the
inverse canonical frame contributes the corresponding density power.
-/

open Set

namespace MMPCheck

/-- The plus sections may have common zeros outside the regular open.
Only the minus sections have to generate the bundle everywhere. -/
theorem sections_log_ratio_lower
    {X Y G I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Finite I]
    {m : ℕ} (hm : 0 < m) (a : G → X) (b : G → Y)
    (u : I → X → ℝ) (v : I → Y → ℝ)
    (cu : ∀ i, Continuous (u i)) (cv : ∀ i, Continuous (v i))
    (nonneg : ∀ i x, 0 ≤ u i x) (gen : ∀ x, ∃ i, 0 < u i x)
    (w : I → G → ℝ) (f g : G → ℝ) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (minus : ∀ i x, u i (a x) = w i x * f x ^ m)
    (plus : ∀ i x, v i (b x) = w i x * g x ^ m) :
    ∃ C : ℝ, ∀ x, C ≤ Real.log (f x / g x) := by
  let := Fintype.ofFinite I
  let U := fun x => ∑ i, u i x
  let V := fun x => ∑ i, v i x
  have contU : Continuous U := continuous_finsetSum _ fun i _ => cu i
  have contV : Continuous V := continuous_finsetSum _ fun i _ => cv i
  have pos (x : X) : 0 < U x := by
    obtain ⟨i, hi⟩ := gen x
    exact Finset.sum_pos' (fun j _ => nonneg j x) ⟨i, Finset.mem_univ _, hi⟩
  have cLog : Continuous (fun x => Real.log (U x)) := contU.log fun x => (pos x).ne'
  obtain ⟨L, low⟩ := isCompact_univ.bddBelow_image cLog.continuousOn
  obtain ⟨D, top⟩ := isCompact_univ.bddAbove_image contV.continuousOn
  have pm : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨(L - Real.log (max D 1)) / m, ?_⟩
  intro x
  have ratio : U (a x) = V (b x) * (f x / g x) ^ m := by
    unfold U V
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [minus, plus, mul_assoc, ← mul_pow, mul_div_cancel₀ _ (hg x).ne']
  have z := div_pos (hf x) (hg x)
  have low' : L ≤ Real.log (U (a x)) := low (mem_image_of_mem _ (mem_univ _))
  have top' : V (b x) ≤ max D 1 :=
    le_trans (show V (b x) ≤ D from top (mem_image_of_mem _ (mem_univ _))) (le_max_left _ _)
  have upper : U (a x) ≤ max D 1 * (f x / g x) ^ m :=
    ratio.le.trans (mul_le_mul_of_nonneg_right top' (pow_pos z _).le)
  have bound := low'.trans (Real.log_le_log (pos _) upper)
  have pd : 0 < max D 1 := zero_lt_one.trans_le (le_max_right _ _)
  rw [Real.log_mul pd.ne' (pow_pos z _).ne', Real.log_pow] at bound
  rw [div_le_iff₀ pm]
  linarith

end MMPCheck
