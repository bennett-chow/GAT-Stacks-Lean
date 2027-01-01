/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Uniform spatial jet bounds and time Lipschitz estimates on compact cores -/

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem compact_time_bounds {J : Set ℝ} {U K : Set E}
    (hJ : IsCompact J) (hconv : Convex ℝ J)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ 1 f (J ×ˢ U)) :
    ∃ C ≥ 0, (∀ t ∈ J, ∀ x ∈ K, ‖f (t, x)‖ ≤ C) ∧
      ∀ s ∈ J, ∀ t ∈ J, ∀ x ∈ K, ‖f (t, x) - f (s, x)‖ ≤ C * |t - s| := by
  have hsub : J ×ˢ K ⊆ J ×ˢ U := prod_mono_right hKU
  obtain ⟨B, hB⟩ := (hJ.prod hK).exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  by_cases hsingle : J.Subsingleton
  · refine ⟨max 0 B, le_max_left _ _, ?_, ?_⟩
    · intro t ht x hx
      exact (hB (t, x) ⟨ht, hx⟩).trans (le_max_right _ _)
    · intro s hs t ht x hx
      rw [hsingle hs ht]
      simp
  · have hJD : UniqueDiffOn ℝ J := uniqueDiffOn_convex hconv
      (hconv.nontrivial_iff_nonempty_interior.mp (not_subsingleton_iff.mp hsingle))
    obtain ⟨L, hL⟩ := (hJ.prod hK).exists_bound_of_continuousOn
      ((hf.continuousOn_fderivWithin (hJD.prod hU.uniqueDiffOn) le_rfl).mono hsub)
    let C := max 0 (max B L)
    have hC : 0 ≤ C := le_max_left _ _
    have hLC : L ≤ C := (le_max_right B L).trans (le_max_right _ _)
    refine ⟨C, hC, ?_, ?_⟩
    · intro t ht x hx
      exact (hB (t, x) ⟨ht, hx⟩).trans ((le_max_left B L).trans (le_max_right _ _))
    · intro s hs t ht x hx
      have hd (u : ℝ) (hu : u ∈ J) : HasFDerivWithinAt (fun v : ℝ => f (v, x))
          ((fderivWithin ℝ f (J ×ˢ U) (u, x)).comp (ContinuousLinearMap.inl ℝ ℝ E)) J u :=
        ((hf (u, x) ⟨hu, hKU hx⟩).differentiableWithinAt (by decide)).hasFDerivWithinAt.comp u
          (hasFDerivAt_prodMk_left u x).hasFDerivWithinAt
          (show MapsTo (fun v : ℝ => (v, x)) J (J ×ˢ U) from fun v hv => ⟨hv, hKU hx⟩)
      have hb (u : ℝ) (hu : u ∈ J) :
          ‖(fderivWithin ℝ f (J ×ˢ U) (u, x)).comp (ContinuousLinearMap.inl ℝ ℝ E)‖ ≤ C := by
        calc
          _ ≤ ‖fderivWithin ℝ f (J ×ˢ U) (u, x)‖ * ‖ContinuousLinearMap.inl ℝ ℝ E‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderivWithin ℝ f (J ×ˢ U) (u, x)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ ℝ E) (norm_nonneg _)
          _ ≤ C := by simpa only [mul_one] using (hL (u, x) ⟨hu, hx⟩).trans hLC
      simpa only [Real.norm_eq_abs] using
        hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hs ht

/-- Coefficient families with m+1 joint derivatives have one bound for all spatial jets through m
and one linear modulus in time on compact cores. All constants are chosen
before the two time points and the spatial point. Only regularity within the
original compact convex time set is used, including a singleton or the empty set. -/
theorem exists_uniform_spatial_jet_bound_and_time_lipschitz
    {ι : Type*} [Finite ι] {J : Set ℝ} {U K : ι → Set E}
    (hJ : IsCompact J) (hconv : Convex ℝ J)
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ U i) {f : ι → ℝ → E → F}
    (m : ℕ) (hf : ∀ i, ContDiffOn ℝ (m + 1) (Function.uncurry (f i)) (J ×ˢ U i)) :
    ∃ C ≥ 0,
      (∀ i t, t ∈ J → ∀ x ∈ K i, ∀ j : ℕ, j ≤ m →
        ‖iteratedFDeriv ℝ j (f i t) x‖ ≤ C) ∧
      ∀ i s, s ∈ J → ∀ t ∈ J, ∀ x ∈ K i, ∀ j : ℕ, j ≤ m →
        ‖iteratedFDeriv ℝ j (f i t) x - iteratedFDeriv ℝ j (f i s) x‖ ≤ C * |t - s| := by
  classical
  let := Fintype.ofFinite ι
  have hb (i : ι) (j : Fin (m + 1)) := compact_time_bounds hJ hconv
    (hU i) (hK i) (hKU i)
    ((hf i).iteratedFDeriv_snd (hU i) j.val (m := 1) (by
      exact_mod_cast (show 1 + j.val ≤ m + 1 by omega)))
  choose C hC hbound hdiff using hb
  let B := ∑ i : ι, ∑ j : Fin (m + 1), C i j
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  have hCB (i : ι) (j : Fin (m + 1)) : C i j ≤ B :=
    (Finset.single_le_sum (fun k _ => hC i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hC k l) (Finset.mem_univ i))
  refine ⟨B, hB, ?_, ?_⟩
  · intro i t ht x hx j hj
    exact (hbound i ⟨j, by omega⟩ t ht x hx).trans (hCB i ⟨j, by omega⟩)
  · intro i s hs t ht x hx j hj
    exact (hdiff i ⟨j, by omega⟩ s hs t ht x hx).trans
      (mul_le_mul_of_nonneg_right (hCB i ⟨j, by omega⟩) (abs_nonneg _))

end RicciFlow.Analysis.Calculus
