/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositiveSurfacePlane
import Mathlib.Topology.Order.IntermediateValue

/-! # Filling a disk bounded by a totally convex set

If a totally convex set lies in a closed coordinate disk and contains its
boundary, the entire closed disk is totally convex. A geodesic excursion out
of the disk would have to cross its boundary both on the way out and back.
-/
noncomputable section
open Set Metric Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

theorem surfaceTotallyConvex_disk_of_boundary_subset
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) {C : Set ℂ}
    (hC : SurfaceTotallyConvex g C) (e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (hboundary : e '' sphere 0 1 ⊆ C) (hsub : C ⊆ e '' closedBall 0 1) :
    SurfaceTotallyConvex g (e '' closedBall 0 1) := by
  intro γ a b hab hgeo hcont ha hb t ht
  let r := fun s => ‖e.symm (γ s)‖
  have hr : ContinuousOn r (Icc a b) :=
    ((e.symm.continuous.comp_continuousOn hcont).norm : _)
  have he (s : ℝ) : γ s ∈ e '' closedBall 0 1 ↔ r s ≤ 1 := by
    constructor
    · rintro ⟨z,hz,heq⟩
      change ‖e.symm (γ s)‖ ≤ 1
      rw [← heq, e.symm_apply_apply]
      exact mem_closedBall_zero_iff.mp hz
    · intro h
      exact ⟨e.symm (γ s),mem_closedBall_zero_iff.mpr h, e.apply_symm_apply _⟩
  have hs (s : ℝ) (h : r s = 1) : γ s ∈ C :=
    hboundary ⟨e.symm (γ s),mem_sphere_zero_iff_norm.mpr h,e.apply_symm_apply _⟩
  by_contra hf
  have hlt : 1 < r t := not_le.mp (mt (he t).mpr hf)
  obtain ⟨i,hi,hri⟩ := intermediate_value_Icc ht.1 (hr.mono (Icc_subset_Icc le_rfl ht.2))
    (show (1:ℝ) ∈ Icc (r a) (r t) from ⟨(he a).mp ha,hlt.le⟩)
  obtain ⟨j,hj,hrj⟩ := intermediate_value_Icc' ht.2 (hr.mono (Icc_subset_Icc ht.1 le_rfl))
    (show (1:ℝ) ∈ Icc (r b) (r t) from ⟨(he b).mp hb,hlt.le⟩)
  have hij : Icc i j ⊆ Icc a b := Icc_subset_Icc hi.1 hj.2
  exact hf (hsub (hC (hi.2.trans hj.1) (fun s hs => hgeo s (hij hs)) (hcont.mono hij)
    (hs i hri) (hs j hrj) ⟨hi.2,hj.1⟩))

end RicciFlow.VolumeDichotomy
