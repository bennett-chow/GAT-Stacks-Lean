/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.Oscillation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Compact control by one affine jet on a connected open parameter set. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem affine_offset_jet {f : E → V} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    let c (z : E) := f z - fderiv ℝ f z z
    DifferentiableAt ℝ c x ∧ ‖fderiv ℝ c x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖x‖ := by
  intro c
  have hd := h.differentiableAt (by simp)
  have hdd := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  refine ⟨hd.sub (hdd.clm_apply differentiableAt_id),?_⟩
  change ‖fderiv ℝ (fun z => f z - fderiv ℝ f z (id z)) x‖ ≤ _
  rw [fderiv_fun_sub hd (hdd.clm_apply differentiableAt_id),
    fderiv_clm_apply hdd differentiableAt_id, fderiv_id,ContinuousLinearMap.comp_id]
  simpa only [id_eq,sub_add_cancel_left,norm_neg,ContinuousLinearMap.opNorm_flip] using
    ((fderiv ℝ (fderiv ℝ f) x).flip.le_opNorm x)

/-- If the Hessian is bounded by D, the first Taylor polynomial at the basepoint approximates
the map in C¹ on every compact subset of a bounded connected open domain. -/
theorem exists_compact_affine_jet_bound (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S K : Set E} {p : E} (hS : IsOpen S) (hc : IsPreconnected S) (hp : p ∈ S)
    (hK : IsCompact K) (hKS : K ⊆ S) {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → V) (D : ℝ), 0 ≤ D → ContDiffOn ℝ ∞ f S →
      (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ D) → ∀ x ∈ K,
        ‖fderiv ℝ f x - fderiv ℝ f p‖ ≤ C*D ∧
        ‖f x - (fderiv ℝ f p x + (f p - fderiv ℝ f p p))‖ ≤ C*D := by
  obtain ⟨A,hA,h₁⟩ := exists_compact_oscillation_bound (E →L[ℝ] V) hS hc hp hK hKS
  obtain ⟨B,hB,h₂⟩ := exists_compact_oscillation_bound V hS hc hp hK hKS
  refine ⟨A+(A+B)*R,by positivity,fun f D hD hf hd => ?_⟩
  let c (z : E) := f z - fderiv ℝ f z z
  have hf' (z : E) (hz : z ∈ S) := hf.contDiffAt (hS.mem_nhds hz)
  have hjet := h₁ (fderiv ℝ f) D hD (fun z hz => ⟨((hf' z hz).fderiv_right (m := 1)
    (by simp)).differentiableAt one_ne_zero,hd z hz⟩)
  have hcx := h₂ c (D*R) (by positivity) (fun z hz => ⟨(affine_offset_jet (hf' z hz)).1,
    (affine_offset_jet (hf' z hz)).2.trans (mul_le_mul (hd z hz) (hbound z hz) (norm_nonneg _) hD)⟩)
  intro x hx
  have hC : A ≤ A+(A+B)*R := by nlinarith [mul_nonneg (add_nonneg hA hB) hR]
  refine ⟨(hjet x hx).trans (mul_le_mul_of_nonneg_right hC hD),?_⟩
  let T := fderiv ℝ f x - fderiv ℝ f p
  have hv : f x - (fderiv ℝ f p x + c p) = T x + (c x - c p) := by
    simp only [T,c,sub_apply]
    abel
  change ‖f x - (fderiv ℝ f p x + c p)‖ ≤ _
  rw [hv]
  calc
    _ ≤ ‖T x‖ + ‖c x - c p‖ := norm_add_le _ _
    _ ≤ (A*D)*R + B*(D*R) := add_le_add ((T.le_opNorm x).trans
      (mul_le_mul (hjet x hx) (hbound x (hKS hx)) (norm_nonneg _) (by positivity))) (hcx x hx)
    _ ≤ _ := by nlinarith [mul_nonneg hA hD]

end DifferentialGeometry.FourManifold
