/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! # Compact-slice bounds for the time-Baire finite-difference cover -/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy

/-- A smooth slice on a compact convex spatial set has one bound for its
values, first differences and centered second differences. These expressions
use only point evaluations, so their bounds are closed under pointwise limits. -/
theorem exists_compact_slice_difference_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ N : ℝ, 0 ≤ N ∧ (∀ x ∈ K, |f x| ≤ N) ∧
      (∀ x ∈ K, ∀ w, x + w ∈ K → |f (x+w)-f x| ≤ N*‖w‖) ∧
      (∀ x ∈ K, ∀ w, x + w ∈ K → x - w ∈ K →
        |f (x+w)-2*f x+f (x-w)| ≤ N*‖w‖^2) := by
  have hf₁ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hf₂ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ f)) :=
    hf₁.fderiv_right (by simp)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf₁.continuous.continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ f)) hf₂.continuous.continuousOn
  let N := max 0 (max A (max B C))
  have hN : 0 ≤ N := le_max_left _ _
  have hAN : A ≤ N := (le_max_left A _).trans (le_max_right 0 _)
  have hBN : B ≤ N := (le_max_left B C).trans
    ((le_max_right A _).trans (le_max_right 0 _))
  have hCN : C ≤ N := (le_max_right B C).trans
    ((le_max_right A _).trans (le_max_right 0 _))
  have hfirst (x : E) (hx : x ∈ K) (w : E) (hw : x+w ∈ K) :
      |f (x+w)-f x| ≤ N*‖w‖ := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun _ _ => hf.differentiable (by simp) _) (fun y hy => (hB y hy).trans hBN)
        hconv hx hw
  have hvalue (x : E) (hx : x ∈ K) : |f x| ≤ N := by
    exact (show |f x| ≤ A by simpa only [Real.norm_eq_abs] using hA x hx).trans hAN
  refine ⟨N, hN, hvalue, hfirst, ?_⟩
  intro x hx w hplus hminus
  let S := K ∩ (fun z => z+w) ⁻¹' K
  have hS : Convex ℝ S := hconv.inter (hconv.translate_preimage_left w)
  let F := fun z => f (z+w)-f z
  have hFd (z : E) : DifferentiableAt ℝ F z :=
    ((differentiableAt_comp_add_right w).mpr
      (hf.differentiable (by simp) _)).sub (hf.differentiable (by simp) _)
  have hFb (z : E) (hz : z ∈ S) : ‖fderiv ℝ F z‖ ≤ N*‖w‖ := by
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => hf₁.differentiable (by simp) _) (fun y hy => (hC y hy).trans hCN)
      hconv hz.1 hz.2
    change ‖fderiv ℝ (fun z => f (z+w)-f z) z‖ ≤ N*‖w‖
    rw [fderiv_fun_sub ((differentiableAt_comp_add_right w).mpr
      (hf.differentiable (by simp) _)) (hf.differentiable (by simp) _),
      fderiv_comp_add_right]
    simpa only [add_sub_cancel_left] using hh
  have hxS : x ∈ S := ⟨hx, hplus⟩
  have hmS : x-w ∈ S := ⟨hminus, by change x-w+w ∈ K; simpa only [sub_add_cancel] using hx⟩
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hFd z) hFb hS hmS hxS
  have heq : F x-F (x-w) = f (x+w)-2*f x+f (x-w) := by
    dsimp only [F]
    rw [sub_add_cancel]
    ring
  rw [heq, Real.norm_eq_abs, sub_sub_cancel] at hh
  simpa only [pow_two, mul_assoc] using hh

end RicciFlow.VolumeDichotomy
