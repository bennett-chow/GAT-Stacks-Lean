/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Stability of scalar pairings in varying inner product spaces. -/
open Filter
open scoped Topology

/-- In varying real inner product spaces, a vanishing strong error can be
paired with an eventually bounded sequence without changing the scalar limit. -/
theorem tendsto_inner_of_norm_sub_zero
    {ι : Type*} {l : Filter ι} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (u v w : ∀ i, E i) {C a : ℝ} (hbound : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (herror : Tendsto (fun i => ‖v i - w i‖) l (𝓝 0))
    (hpair : Tendsto (fun i => inner ℝ (u i) (w i)) l (𝓝 a)) :
    Tendsto (fun i => inner ℝ (u i) (v i)) l (𝓝 a) := by
  have hsmall : Tendsto (fun i => |inner ℝ (u i) (v i - w i)|) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (by simpa only [mul_zero] using herror.const_mul C)
    filter_upwards [hbound] with i hi
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hzero : Tendsto (fun i => inner ℝ (u i) (v i - w i)) l (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using hsmall.neg) hsmall
      (fun i => neg_abs_le _) (fun i => le_abs_self _)
  have hh := hpair.add hzero
  simpa only [inner_sub_right, add_sub_cancel, add_zero] using hh
