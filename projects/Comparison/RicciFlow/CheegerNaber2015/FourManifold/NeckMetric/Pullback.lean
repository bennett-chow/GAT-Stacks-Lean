/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Bilinear
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.EuclideanCover
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform Cartesian C¹ stability under a C² perturbation of any orthogonal parameter change. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "Forms" => V →L[ℝ] V →L[ℝ] ℝ
local notation "EndV" => V →L[ℝ] V

set_option backward.isDefEq.respectTransparency false in
/-- A single absolute constant controls the Cartesian metric after any near-orthogonal
change of parameters. Only the coefficient and its first derivative, and the first two
derivatives of the map at the indicated points, enter the bound. -/
theorem exists_cartesian_metric_jet_bound : ∃ C ≥ (1:ℝ),
    ∀ (A : V → Forms) (F : V → V) (O : V ≃ₗᵢ[ℝ] V) (x : V) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    DifferentiableAt ℝ A (F x) → ContDiffAt ℝ ∞ F x →
    ‖A (F x) - cartesianFlatMetric‖ ≤ δ → ‖fderiv ℝ A (F x)‖ ≤ δ →
    ‖fderiv ℝ F x - O.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ →
    ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ δ →
    let B := fun z => (A (F z)).bilinearComp (fderiv ℝ F z) (fderiv ℝ F z)
    ‖B x - cartesianFlatMetric‖ ≤ C * δ ∧ ‖fderiv ℝ B x‖ ≤ C * δ := by
  let P (u : Forms × EndV) := u.1.bilinearComp u.2 u.2
  have hp : ContDiff ℝ ∞ P := by
    let T := ContinuousLinearMap.flipₗᵢ ℝ V V ℝ
    exact T.toContinuousLinearEquiv.contDiff.comp
      ((T.toContinuousLinearEquiv.contDiff.comp (contDiff_fst.clm_comp contDiff_snd)).clm_comp
        contDiff_snd)
  let K := closedBall (0 : Forms × EndV) 2
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0 : Forms × EndV) 2).exists_bound_of_continuousOn
    (hp.continuous_fderiv (by simp)).continuousOn
  let C := max c 1
  have hC : 1 ≤ C := le_max_right ..
  have hCB (u : Forms × EndV) (hu : u ∈ K) : ‖fderiv ℝ P u‖ ≤ C :=
    (hc u hu).trans (le_max_left ..)
  refine ⟨2*C,by linarith,?_⟩
  intro A F O x δ hδ hδ' hA hF h₀ h₁ h₂ h₃
  let L := O.toContinuousLinearEquiv.toContinuousLinearMap
  let J (z : V) := (A (F z),fderiv ℝ F z)
  let p := (cartesianFlatMetric,L)
  have hfp : ‖p‖ ≤ 1 := norm_prod_le_iff.mpr
    ⟨norm_innerSL_le ℝ,O.toLinearIsometry.norm_toContinuousLinearMap_le⟩
  have hd : ‖J x - p‖ ≤ δ := norm_prod_le_iff.mpr ⟨h₀,h₂⟩
  have hJ : ‖J x‖ ≤ 2 := by linarith [norm_le_norm_sub_add (J x) p]
  have hxK : J x ∈ K := by simpa [K] using hJ
  have hpK : p ∈ K := by simpa [K] using (hfp.trans (by norm_num : (1:ℝ) ≤ 2))
  have he : P p = cartesianFlatMetric := by
    ext u v
    exact O.inner_map_map u v
  change ‖P (J x) - cartesianFlatMetric‖ ≤ _ ∧ ‖fderiv ℝ (P ∘ J) x‖ ≤ _
  refine ⟨?_,?_⟩
  · rw [← he]
    have h := (convex_closedBall (0 : Forms × EndV) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hp.differentiable (by simp) y) hCB hpK hxK
    exact (h.trans (mul_le_mul_of_nonneg_left hd (by linarith))).trans
      (mul_le_mul_of_nonneg_right (by linarith) hδ)
  · have hf := hF.differentiableAt (by simp)
    have hdf := (hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hJA : DifferentiableAt ℝ J x := (hA.comp x hf).prodMk hdf
    rw [fderiv_comp x (hp.differentiable (by simp) _) hJA]
    have hJJ : fderiv ℝ J x = ((fderiv ℝ A (F x)).comp (fderiv ℝ F x)).prod
        (fderiv ℝ (fderiv ℝ F) x) := by
      rw [← fderiv_comp x hA hf]
      exact (hA.comp x hf).fderiv_prodMk hdf
    have hL : ‖fderiv ℝ F x‖ ≤ 2 := (norm_prod_le_iff.mp hJ).2
    have hJd : ‖fderiv ℝ J x‖ ≤ 2 * δ := by
      rw [hJJ,ContinuousLinearMap.opNorm_prod,norm_prod_le_iff]
      exact ⟨((fderiv ℝ A (F x)).opNorm_comp_le _).trans
        ((mul_le_mul h₁ hL (norm_nonneg _) hδ).trans_eq (mul_comm ..)),h₃.trans (by linarith)⟩
    exact ((fderiv ℝ P (J x)).opNorm_comp_le _).trans
      ((mul_le_mul (hCB _ hxK) hJd (norm_nonneg _) (by linarith)).trans_eq (by ring))

end DifferentialGeometry.FourManifold
