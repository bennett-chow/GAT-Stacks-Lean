/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceDiskExtension
import DifferentialGeometry.Topology.Embedding.Extension
import DifferentialGeometry.Topology.Manifold.ClosedBall
import DifferentialGeometry.Topology.Manifold.ImmersionInterior
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Ambient extension of a smooth disk coordinate
Smoothness on a closed disk and a Lipschitz bound for the inverse suffice to
extend a disk coordinate to a smooth diffeomorphism of the plane. The lower
bound on the derivative extends from the interior to the circle by continuity.
-/
noncomputable section

open Set Metric Filter Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

/-- Smoothness within the closed disk suffices for a smooth function on the
plane agreeing with the prescribed values, including the boundary. -/
theorem exists_contDiff_eqOn_closed_complex_disk {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ G : ℂ → F, ContDiff ℝ ∞ G ∧ EqOn G f (closedBall 0 1) := by
  let V := EuclideanSpace ℝ (Fin 2)
  let e := Complex.orthonormalBasisOneI.repr
  let : ChartedSpace (EuclideanHalfSpace (1+1)) (ClosedCell (1+1)) :=
    Handle.closedCellChartedSpaceSucc 1
  let : IsManifold (𝓡∂ (1+1)) ∞ (ClosedCell (1+1)) := Handle.closedCellIsManifold 1
  let i : ClosedCell (1+1) → V := Subtype.val
  have hi := isSmoothEmbedding_closedCell_inclusion 1
  have hm (x : ClosedCell (1+1)) : e.symm (i x) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, e.symm.norm_map]
    exact x.property
  have hs : ContMDiff (𝓡∂ (1+1)) 𝓘(ℝ, F) ∞ (fun x => f (e.symm (i x))) :=
    hf.contMDiffOn.comp_contMDiff
      (e.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp hi.contMDiff) hm
  have himg : i '' univ = closedBall (0 : V) 1 := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact mem_closedBall_zero_iff.mpr y.property
    · exact fun hx => ⟨⟨x, mem_closedBall_zero_iff.mp hx⟩, mem_univ _, rfl⟩
  obtain ⟨G, hG, heq⟩ := hi.exists_contDiff_extension_halfspace_of_isClosed_image hs
    (by change IsClosed (i '' univ); rw [himg]; exact isClosed_closedBall)
  refine ⟨G ∘ e, hG.comp e.toContinuousLinearEquiv.contDiff, ?_⟩
  intro z hz
  let x : ClosedCell (1+1) := ⟨e z, by rw [e.norm_map]; exact mem_closedBall_zero_iff.mp hz⟩
  simpa only [i, x, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using
    heq (mem_univ x)

/-- A lower Lipschitz bound for a smooth map on the closed unit disk holds
for the derivative in every direction, including at the circle. -/
theorem norm_le_mul_norm_fderiv_closed_complex_disk
    {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G) {C : ℝ}
    (hl : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      dist x y ≤ C * dist (G x) (G y)) (x : ℂ) (hx : x ∈ closedBall 0 1) (v : ℂ) :
    ‖v‖ ≤ C * ‖fderiv ℝ G x v‖ := by
  have hb (y : ℂ) (hy : y ∈ ball 0 1) : ‖v‖ ≤ C * ‖fderiv ℝ G y v‖ := by
    have hlim := ((hG.differentiable (by simp) y).hasFDerivAt.lim_real v).norm
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have ht : Tendsto (fun t : ℝ => y + t⁻¹ • v) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).add (hi.smul_const v)
    apply ge_of_tendsto (hlim.const_mul C)
    filter_upwards [ht (isOpen_ball.mem_nhds hy), eventually_gt_atTop (0 : ℝ)] with t hyt ht
    have he := hl (y + t⁻¹ • v) (ball_subset_closedBall hyt) y (ball_subset_closedBall hy)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), dist_eq_norm] at he
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hh := mul_le_mul_of_nonneg_left he ht.le
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hh
    linarith only [hh, mul_left_comm t C ‖G (y + t⁻¹ • v) - G y‖]
  apply le_on_closure hb continuousOn_const
    ((continuous_const.mul
      (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).norm)).continuousOn)
  rwa [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]

/-- A smooth disk parametrization with a Lipschitz inverse on its image
extends to an ambient plane diffeomorphism. -/
theorem exists_diffeomorph_eqOn_closed_complex_disk_of_lower_lipschitz
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) {C : ℝ}
    (hl : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      dist x y ≤ C * dist (f x) (f y)) :
    ∃ e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, EqOn (e : ℂ → ℂ) f (closedBall 0 1) := by
  obtain ⟨G, hG, heq⟩ := exists_contDiff_eqOn_closed_complex_disk hf
  have hlow (x) (hx : x ∈ closedBall (0 : ℂ) 1) (y) (hy : y ∈ closedBall (0 : ℂ) 1) :
      dist x y ≤ C * dist (G x) (G y) := by rw [heq hx, heq hy]; exact hl x hx y hy
  have hinj : InjOn G (closedBall 0 1) := by
    intro x hx y hy he
    have h := hlow x hx y hy
    rwa [he, dist_self, mul_zero, dist_le_zero] at h
  obtain ⟨e, he⟩ := exists_diffeomorph_eqOn_closedBall_of_injOn_of_localDiffeomorph
    zero_lt_one hinj (fun x hx => by
      apply isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hG.contMDiff
        BoundarylessManifold.isInteriorPoint rfl
      rw [mfderiv_eq_fderiv]
      change Function.Injective (fderiv ℝ G x).toLinearMap
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      change (fderiv ℝ G x) v = 0 at hv
      have h := norm_le_mul_norm_fderiv_closed_complex_disk hG hlow x hx v
      rwa [hv, norm_zero, mul_zero, norm_le_zero_iff] at h)
  exact ⟨e, he.trans heq⟩

end RicciFlow.VolumeDichotomy
