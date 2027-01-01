/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceDiskBoundaryExtension
import RicciFlow.VolumeDichotomy.SurfaceDiskIsothermal
import DifferentialGeometry.Geometry.Metric.CompletenessPullback
import DifferentialGeometry.Analysis.Complex.RiemannMapping.InverseBoundary

/-! # Boundary-regular isothermal parametrization of a prescribed disk
The analytic coordinate fixes the disk as a set. Its inverse is smooth on the
closed disk and satisfies a lower Lipschitz bound there. Those properties give
an ambient diffeomorphism of the plane representing the same coordinate.
-/
noncomputable section
open Set Metric Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Every smooth metric on the plane admits a disk-preserving ambient
diffeomorphism that is conformal from the Euclidean disk to the metric disk. -/
theorem exists_isothermal_reparametrization_closed_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) :
    ∃ A : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      A '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ z ∈ ball 0 1, ∃ a : ℝ, 0 < a ∧ ∀ v w : ℂ,
        g.inner (A z) (fderiv ℝ A z v) (fderiv ℝ A z w) = a * inner ℝ v w := by
  obtain ⟨e,f,ψ,hes,he,hei,hfs,hft,hf,_,hψt,_,_,_,hψi,hconf⟩ :=
    exists_buffered_isothermal_disk_coordinates g
  obtain ⟨C,_,H,hC,_,hs,_,hInv⟩ :=
    Complex.exists_bilipschitz_riemann_map_comp_extension_of_buffered_disk
    e f (by norm_num : (1:ℝ)<3) hes he hei hfs hft hf
  let G := fun z : ℂ => (H.symm (diskRetraction z) : ℂ)
  have heq (z : ℂ) (hz : z ∈ closedBall 0 1) : G z = H.symm ⟨z,hz⟩ := by
    exact congrArg (fun q => (H.symm q : ℂ)) (diskRetraction_coe ⟨z,hz⟩)
  have hlow (x : ℂ) (hx : x ∈ closedBall 0 1) (y : ℂ) (hy : y ∈ closedBall 0 1) :
      dist x y ≤ (C:ℝ) * dist (G x) (G y) := by
    rw [heq x hx, heq y hy]
    simpa only [Homeomorph.apply_symm_apply, Subtype.dist_eq] using
      hC.dist_le_mul (H.symm ⟨x,hx⟩) (H.symm ⟨y,hy⟩)
  obtain ⟨A,hA⟩ := exists_diffeomorph_eqOn_closed_complex_disk_of_lower_lipschitz hs hlow
  change EqOn (A : ℂ → ℂ) G (closedBall 0 1) at hA
  refine ⟨A, Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [hA hz, heq z hz]
    exact (H.symm ⟨z,hz⟩).property
  · intro z hz
    let x := H ⟨z,hz⟩
    refine ⟨x,x.property,?_⟩
    rw [hA x.property, heq _ x.property]
    exact congrArg Subtype.val (H.symm_apply_apply ⟨z,hz⟩)
  · intro z hz
    have hloc : (A : ℂ → ℂ) =ᶠ[𝓝 z] ψ.symm := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      rw [hA (ball_subset_closedBall hy), heq y (ball_subset_closedBall hy), hInv y hy, hψi]
    rw [hloc.self_of_nhds, hloc.fderiv_eq]
    exact hconf z (hψt ▸ hz)

/-- Any ambient smooth disk chart can be reparametrized on exactly the same
closed image so that its interior coordinates are isothermal. -/
theorem exists_isothermal_parametrization_image_closed_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) :
    ∃ B : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      B '' closedBall 0 1 = e '' closedBall 0 1 ∧
      ∀ z ∈ ball 0 1, ∃ a : ℝ, 0 < a ∧ ∀ v w : ℂ,
        g.inner (B z) (fderiv ℝ B z v) (fderiv ℝ B z w) = a * inner ℝ v w := by
  obtain ⟨A,ha,hconf⟩ := exists_isothermal_reparametrization_closed_disk
    (Diffeomorph.pullbackMetricCross g e)
  refine ⟨A.trans e, ?_, ?_⟩
  · change (e ∘ A) '' closedBall 0 1 = _
    rw [Set.image_comp, ha]
  · intro z hz
    obtain ⟨a,hpos,h⟩ := hconf z hz
    refine ⟨a,hpos,fun v w => ?_⟩
    have he := h v w
    have hmetric := Diffeomorph.pullbackMetricCross_inner g e (A z)
      (fderiv ℝ A z v) (fderiv ℝ A z w)
    have hscalar := hmetric.symm.trans he
    rw [mfderiv_eq_fderiv] at hscalar
    change g.inner (e (A z)) (fderiv ℝ (e ∘ A) z v) (fderiv ℝ (e ∘ A) z w) = _
    rw [fderiv_comp z (e.contMDiff.contDiff.differentiable (by simp) _)
      (A.contMDiff.contDiff.differentiable (by simp) _)]
    exact hscalar

end RicciFlow.VolumeDichotomy
