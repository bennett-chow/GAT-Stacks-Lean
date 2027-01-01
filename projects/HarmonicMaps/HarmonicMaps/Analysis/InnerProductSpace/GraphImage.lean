/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.GraphImageReset
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Affine graph images from a small ambient projection error

The image is formed by the actual map `a + x + e (a + x + u x)`.
Orthogonal coordinates give its exact graph, with uniform slope and curvature
reset on a convex open patch. The product norm costs at most two in the
affine chart, and four in its second derivative estimate.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Submodule ℝ E) [CompleteSpace P]

local instance graphImageNormedSpace : NormedSpace ℝ P := P.normedSpace
local instance graphImageOrthogonalNormedSpace : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace

/-- An actual affine graph image has a new graph on its exact horizontal
image. Its derivative bounds reset independently of the old slope and
scale-normalized curvature bounds below one. No extension of the input graph
or fixed-set inference is used. -/
theorem exists_contDiffOn_graph_image_of_error
    (a : E) {u : P → Pᗮ} {e : E → E} {U : Set P} {ε : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hU : IsOpen U) (hUc : Convex ℝ U) (hu : ContDiffOn ℝ 2 u U)
    (he : ContDiff ℝ 2 e) (hε : 4 * ε < 1)
    (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hu2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 / r)
    (he1 : ∀ x ∈ U, ‖fderiv ℝ e (a + (x : E) + (u x : E))‖ ≤ ε)
    (he2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ e) (a + (x : E) + (u x : E))‖ ≤ (ε : ℝ) / r) :
    let H : P → P := fun x => x + P.orthogonalProjectionOnto (e (a + (x : E) + (u x : E)))
    ∃ g : P → Pᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
      (fun x : P => a + (x : E) + e (a + (x : E) + (u x : E))) '' U =
        (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (e (a + (x : E) + (u x : E)))) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ ‖e (a + (x : E) + (u x : E))‖) ∧
      (∀ x ∈ U, ‖fderiv ℝ g (H x)‖ ≤ 4 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
        8 * (ε : ℝ) / (r * (1 - 4 * (ε : ℝ)) ^ 3)) ∧
      LipschitzOnWith (4 * ε) (fun x => H x - x) U := by
  let A : P × Pᗮ →L[ℝ] E := P.subtypeL.coprod Pᗮ.subtypeL
  let T : P × Pᗮ → E := fun w => a + A w
  have hT : ContDiff ℝ 2 T := contDiff_const.add A.contDiff
  have hA : ‖A‖ ≤ 2 := by
    apply opNorm_le_bound _ (by norm_num)
    intro w
    change ‖(w.1 : E) + (w.2 : E)‖ ≤ 2 * ‖w‖
    apply (norm_add_le _ _).trans
    simp only [Submodule.norm_coe, Prod.norm_def]
    linarith [le_max_left ‖w.1‖ ‖w.2‖, le_max_right ‖w.1‖ ‖w.2‖]
  have hDT : fderiv ℝ T = fun _ => A := by
    funext w
    exact (A.hasFDerivAt.const_add a).fderiv
  let f : P × Pᗮ → E := e ∘ T
  have hf : ContDiff ℝ 2 f := he.comp hT
  have hTgraph (x : P) : T (x, u x) = a + (x : E) + (u x : E) := by
    simp only [T, A, coprod_apply, Submodule.subtypeL_apply, add_assoc]
  have hcoord (Q : Submodule ℝ E) [Q.HasOrthogonalProjection] (x : P) (hx : x ∈ U) :
      ‖fderiv ℝ (Q.orthogonalProjectionOnto ∘ f) (x, u x)‖ ≤ 4 * (ε : ℝ) ∧
      ‖fderiv ℝ (fderiv ℝ (Q.orthogonalProjectionOnto ∘ f)) (x, u x)‖ ≤ 4 * (ε : ℝ) / r := by
    have hd : ‖fderiv ℝ f (x, u x)‖ ≤ 2 * (ε : ℝ) := by
      rw [fderiv_comp _ (he.differentiable (by norm_num) _)
        (hT.differentiable (by norm_num) _), hDT]
      apply (opNorm_comp_le _ _).trans
      rw [hTgraph]
      calc
        _ ≤ (ε : ℝ) * 2 := mul_le_mul (he1 x hx) hA (norm_nonneg _) ε.coe_nonneg
        _ = _ := mul_comm _ _
    have hd2 : ‖fderiv ℝ (fderiv ℝ f) (x, u x)‖ ≤ 4 * (ε : ℝ) / r := by
      have h := (hT.contDiffAt (x := (x, u x))).norm_fderiv_fderiv_comp_le he.contDiffAt
      rw [hDT, fderiv_const_apply, ContinuousLinearMap.opNorm_zero,
        mul_zero, zero_add, hTgraph] at h
      apply h.trans
      calc
        _ ≤ ((ε : ℝ) / r) * 2 ^ 2 := by gcongr; exact he2 x hx
        _ = _ := by ring
    constructor
    · rw [fderiv_comp _ Q.orthogonalProjectionOnto.differentiableAt
        (hf.differentiable (by norm_num) _), Q.orthogonalProjectionOnto.fderiv]
      apply (opNorm_comp_le _ _).trans
      calc
        _ ≤ 1 * (2 * (ε : ℝ)) :=
          mul_le_mul Q.orthogonalProjectionOnto_norm_le hd (norm_nonneg _) (by norm_num)
        _ ≤ _ := by nlinarith [ε.coe_nonneg]
    · apply (hf.contDiffAt.norm_fderiv_fderiv_clm_comp_le Q.orthogonalProjectionOnto).trans
      simpa only [one_mul] using
        mul_le_mul Q.orthogonalProjectionOnto_norm_le hd2
          (norm_nonneg (fderiv ℝ (fderiv ℝ f) (x, u x))) (by norm_num : (0 : ℝ) ≤ 1)
  let h : P × Pᗮ → P := P.orthogonalProjectionOnto ∘ f
  let v : P × Pᗮ → Pᗮ := Pᗮ.orthogonalProjectionOnto ∘ f
  have hh : ContDiff ℝ 2 h := P.orthogonalProjectionOnto.contDiff.comp hf
  have hv : ContDiff ℝ 2 v := Pᗮ.orthogonalProjectionOnto.contDiff.comp hf
  obtain ⟨g, hg, _, hgv, hg1, hg2, hhl⟩ :=
    exists_contDiffOn_graph_image_with_reset_at_scale hr hU hUc (Subset.refl U) hu hh hv hε
      (by positivity : (0 : ℝ) ≤ 4 * (ε : ℝ)) hu1 hu2
      (by intro x hx; simpa using (hcoord P x hx).1)
      (by intro x hx; simpa using (hcoord P x hx).2)
      (fun x hx => (hcoord Pᗮ x hx).1) (fun x hx => (hcoord Pᗮ x hx).2)
  let H : P → P := fun x => x + h (x, u x)
  have hparam (x : P) (hx : x ∈ U) :
      a + (H x : E) + (g (H x) : E) = a + (x : E) + e (a + (x : E) + (u x : E)) := by
    rw [hgv x hx]
    change a + ((x : E) + P.starProjection (e (T (x, u x)))) +
      Pᗮ.starProjection (e (T (x, u x))) = _
    rw [add_assoc a, add_assoc (x : E), P.starProjection_add_starProjection_orthogonal, hTgraph]
    abel
  have hH (x : P) : H x = x + P.orthogonalProjectionOnto (e (a + (x : E) + (u x : E))) := by
    change x + P.orthogonalProjectionOnto (e (T (x, u x))) = _
    rw [hTgraph]
  change ∃ g : P → Pᗮ, _
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [← hH] using hg
  · simp only [← hH]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨H x, ⟨x, hx, rfl⟩, hparam x hx⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hparam x hx).symm⟩
  · intro x hx
    simpa only [← hH, v, f, Function.comp_apply, hTgraph] using hgv x hx
  · intro x hx
    dsimp only
    rw [← hH, hgv x hx]
    simpa only [v, f, Function.comp_apply, hTgraph] using
      Pᗮ.norm_orthogonalProjectionOnto_apply_le (e (T (x, u x)))
  · intro x hx
    simpa only [← hH, NNReal.coe_mul, NNReal.coe_ofNat] using hg1 x hx
  · intro x hx
    have ht := hg2 x hx
    norm_num only [NNReal.coe_mul, NNReal.coe_ofNat] at ht
    simpa only [← hH, show (2 : ℝ) * (4 * (ε : ℝ)) = 8 * (ε : ℝ) by ring] using ht
  · simpa only [← hH, H, add_sub_cancel_left] using hhl

end Submodule
