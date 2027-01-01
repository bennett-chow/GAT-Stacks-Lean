/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.GraphImage

/-!
# Actual images under maps close to an affine projection

The reference affine plane is `a + P`. A small derivative error from its
orthogonal projection and a scale-normalized Hessian bound give a graph for
the image of an old graph, over the exact horizontal image.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Submodule ℝ E) [CompleteSpace P]

local instance projectionGraphImageNormedSpace : NormedSpace ℝ P := P.normedSpace
local instance projectionGraphImageOrthogonalNormedSpace : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace

/-- Scale-correct graph reset for the actual image under an approximate
affine projection. The exact image and parameter identity are retained. -/
theorem exists_contDiffOn_graph_image_of_approx_projection
    (a : E) {u : P → Pᗮ} {f : E → E} {U : Set P} {ε : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hU : IsOpen U) (hUc : Convex ℝ U) (hu : ContDiffOn ℝ 2 u U)
    (hf : ContDiff ℝ 2 f) (hε : 4 * ε < 1)
    (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hu2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 / r)
    (hf1 : ∀ x ∈ U, ‖fderiv ℝ f (a + (x : E) + (u x : E)) - P.starProjection‖ ≤ ε)
    (hf2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ f) (a + (x : E) + (u x : E))‖ ≤ (ε : ℝ) / r) :
    let R : P → E := fun x => a + (x : E) + (u x : E)
    let H : P → P := fun x => P.orthogonalProjectionOnto (f (R x) - a)
    ∃ g : P → Pᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
      (f ∘ R) '' U = (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (f (R x) - a)) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ ‖f (R x) - (a + (x : E))‖) ∧
      (∀ x ∈ U, ‖fderiv ℝ g (H x)‖ ≤ 4 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
        8 * (ε : ℝ) / (r * (1 - 4 * (ε : ℝ)) ^ 3)) ∧
      LipschitzOnWith (4 * ε) (fun x => H x - x) U ∧ IsOpen (H '' U) ∧
      InjOn (f ∘ R) U ∧
      ∀ (b : P) (s : ℝ), 0 ≤ s → Metric.closedBall b s ⊆ U →
        Metric.closedBall (H b) ((1 - 4 * (ε : ℝ)) * s) ⊆ H '' U := by
  let b := a - P.starProjection a
  let e : E → E := fun z => f z - (P.starProjection z + b)
  have he : ContDiff ℝ 2 e := hf.sub (P.starProjection.contDiff.add contDiff_const)
  have heD (z : E) : fderiv ℝ e z = fderiv ℝ f z - P.starProjection := by
    rw [fderiv_fun_sub (hf.differentiable (by norm_num) _)
      (P.starProjection.differentiableAt.add_const b), fderiv_add_const, P.starProjection.fderiv]
  have heDD (z : E) : fderiv ℝ (fderiv ℝ e) z = fderiv ℝ (fderiv ℝ f) z := by
    rw [funext heD, fderiv_sub_const]
  have heval (x : P) : e (a + (x : E) + (u x : E)) =
      f (a + (x : E) + (u x : E)) - (a + (x : E)) := by
    dsimp only [e, b]
    rw [map_add, map_add, P.starProjection_mem_subspace_eq_self,
      P.starProjection_apply_eq_zero_iff.mpr (u x).property, add_zero]
    congr 1
    abel
  obtain ⟨g, hg, himage, hparam, hheight, hg1, hg2, hHlip⟩ :=
    P.exists_contDiffOn_graph_image_of_error a hr hU hUc hu he hε hu1 hu2
      (by intro x hx; rw [heD]; exact hf1 x hx)
      (by intro x hx; rw [heDD]; exact hf2 x hx)
  let R : P → E := fun x => a + (x : E) + (u x : E)
  let H : P → P := fun x => P.orthogonalProjectionOnto (f (R x) - a)
  have hH (x : P) : x + P.orthogonalProjectionOnto (e (R x)) = H x := by
    change x + P.orthogonalProjectionOnto (e (a + (x : E) + (u x : E))) = _
    rw [heval]
    dsimp only [H, R]
    rw [map_sub, map_add, P.orthogonalProjectionOnto_mem_subspace_eq_self, map_sub]
    abel
  have hV (x : P) : Pᗮ.orthogonalProjectionOnto (e (R x)) =
      Pᗮ.orthogonalProjectionOnto (f (R x) - a) := by
    change Pᗮ.orthogonalProjectionOnto (e (a + (x : E) + (u x : E))) = _
    rw [heval]
    dsimp only [R]
    rw [map_sub, map_add, Pᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (P.le_orthogonal_orthogonal x.property), add_zero, map_sub]
  have himap (x : P) : a + (x : E) + e (R x) = f (R x) := by
    change a + (x : E) + e (a + (x : E) + (u x : E)) = _
    rw [heval]
    abel
  have hHfun : (fun x : P => x + P.orthogonalProjectionOnto (e (a + (x : E) + (u x : E)))) = H :=
    funext hH
  have hifun : (fun x : P => a + (x : E) + e (a + (x : E) + (u x : E))) = f ∘ R :=
    funext himap
  have hHpoint (x : P) : x + P.orthogonalProjectionOnto (e (a + (x : E) + (u x : E))) =
      P.orthogonalProjectionOnto (f (a + (x : E) + (u x : E)) - a) := hH x
  have hHl : LipschitzOnWith (4 * ε) (fun x => H x - x) U := by
    simpa only [hHpoint] using hHlip
  obtain ⟨j, hj, hjs, hjt, _⟩ := hHl.exists_openPartialHomeomorph_of_sub_id hU hε
  change ∃ g : P → Pᗮ, _
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, hHl, ?_, ?_, ?_⟩
  · rwa [hHfun] at hg
  · rwa [hHfun, hifun] at himage
  · intro x hx
    have h := hparam x hx
    change g (x + P.orthogonalProjectionOnto (e (R x))) = Pᗮ.orthogonalProjectionOnto (e (R x)) at h
    rwa [hH, hV] at h
  · intro x hx
    have h := hheight x hx
    rw [heval] at h
    simpa only [hHpoint] using h
  · simpa only [hHpoint] using hg1
  · simpa only [hHpoint] using hg2
  · exact hjt ▸ j.open_target
  · intro x hx y hy hxy
    apply j.injOn (hjs ▸ hx) (hjs ▸ hy)
    rw [hj, hj]
    exact congrArg (fun z : E => P.orthogonalProjectionOnto (z - a)) hxy
  · intro b s hs hball
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
      hHl.closedBall_subset_image_of_sub_id hs hball

end Submodule
