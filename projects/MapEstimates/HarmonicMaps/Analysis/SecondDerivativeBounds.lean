/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Second derivative bounds for composition and inversion

The second derivative is represented by the iterated Fréchet derivative, a
continuous linear map with values in continuous linear maps. Explicit estimates
retain the separate first and second derivative factors needed for graph transport.
-/
open ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The second derivative chain rule requires regularity only at the evaluation points. -/
theorem ContDiffAt.fderiv_fderiv_comp_apply {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g (f x)) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (g ∘ f)) x v w =
      fderiv 𝕜 g (f x) (fderiv 𝕜 (fderiv 𝕜 f) x v w) +
      fderiv 𝕜 (fderiv 𝕜 g) (f x) (fderiv 𝕜 f x v) (fderiv 𝕜 f x w) := by
  have hdf := hf.differentiableAt (by norm_num)
  have hDdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfun : fderiv 𝕜 (g ∘ f) =ᶠ[nhds x]
      fun y => (fderiv 𝕜 g (f y)).comp (fderiv 𝕜 f y) := by
    filter_upwards [hf.eventually (by norm_num),
      hdf.continuousAt.eventually (hg.eventually (by norm_num))] with y hfy hgy
    exact fderiv_comp y (hgy.differentiableAt (by norm_num))
      (hfy.differentiableAt (by norm_num))
  have hcomp := fderiv_clm_comp (hDdg.comp x hdf) hDdf
  simp only [Function.comp_def] at hcomp
  rw [hfun.fderiv_eq, hcomp, fderiv_fun_comp x hDdg hdf]
  rfl

/-- The second derivative chain rule, evaluated on two vectors. -/
theorem fderiv_fderiv_comp_apply {f : E → F} {g : F → G}
    (hf : ContDiff 𝕜 2 f) (hg : ContDiff 𝕜 2 g) (x v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (g ∘ f)) x v w =
      fderiv 𝕜 g (f x) (fderiv 𝕜 (fderiv 𝕜 f) x v w) +
      fderiv 𝕜 (fderiv 𝕜 g) (f x) (fderiv 𝕜 f x v) (fderiv 𝕜 f x w) :=
  hf.contDiffAt.fderiv_fderiv_comp_apply hg.contDiffAt v w

/-- The second derivative of a composition, with the separate sharp chain-rule factors. -/
theorem ContDiffAt.norm_fderiv_fderiv_comp_le {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g (f x)) :
    ‖fderiv 𝕜 (fderiv 𝕜 (g ∘ f)) x‖ ≤
      ‖fderiv 𝕜 g (f x)‖ * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ +
      ‖fderiv 𝕜 (fderiv 𝕜 g) (f x)‖ * ‖fderiv 𝕜 f x‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [hf.fderiv_fderiv_comp_apply hg]
  calc
    _ ≤ ‖fderiv 𝕜 g (f x) (fderiv 𝕜 (fderiv 𝕜 f) x v w)‖ +
        ‖fderiv 𝕜 (fderiv 𝕜 g) (f x) (fderiv 𝕜 f x v) (fderiv 𝕜 f x w)‖ := norm_add_le _ _
    _ ≤ ‖fderiv 𝕜 g (f x)‖ * (‖fderiv 𝕜 (fderiv 𝕜 f) x‖ * ‖v‖ * ‖w‖) +
        ‖fderiv 𝕜 (fderiv 𝕜 g) (f x)‖ * (‖fderiv 𝕜 f x‖ * ‖v‖) *
          (‖fderiv 𝕜 f x‖ * ‖w‖) := by
      apply add_le_add
      · exact (le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (le_opNorm₂ _ _ _) (norm_nonneg _))
      · apply (le_opNorm₂ _ _ _).trans
        gcongr
        · exact le_opNorm _ _
        · exact le_opNorm _ _
    _ = _ := by ring

/-- The second derivative of a composition, with the separate sharp chain-rule factors. -/
theorem norm_fderiv_fderiv_comp_le {f : E → F} {g : F → G}
    (hf : ContDiff 𝕜 2 f) (hg : ContDiff 𝕜 2 g) (x : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 (g ∘ f)) x‖ ≤
      ‖fderiv 𝕜 g (f x)‖ * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ +
      ‖fderiv 𝕜 (fderiv 𝕜 g) (f x)‖ * ‖fderiv 𝕜 f x‖ ^ 2 :=
  hf.contDiffAt.norm_fderiv_fderiv_comp_le hg.contDiffAt

namespace OpenPartialHomeomorph

/-- Second derivative of a local inverse, using only regularity at the paired points. -/
theorem fderiv_fderiv_symm_apply (e : OpenPartialHomeomorph E F) {x : F}
    (hx : x ∈ e.target) (he : ContDiffAt 𝕜 2 e (e.symm x))
    (hi : ContDiffAt 𝕜 2 e.symm x) (v w : F) :
    fderiv 𝕜 (fderiv 𝕜 e.symm) x v w =
      - fderiv 𝕜 e.symm x
        (fderiv 𝕜 (fderiv 𝕜 e) (e.symm x)
          (fderiv 𝕜 e.symm x v) (fderiv 𝕜 e.symm x w)) := by
  have hde := he.differentiableAt (by norm_num)
  have hdi := hi.differentiableAt (by norm_num)
  have hleft (u : E) : fderiv 𝕜 e.symm x (fderiv 𝕜 e (e.symm x) u) = u := by
    have hdi' : DifferentiableAt 𝕜 e.symm (e (e.symm x)) := by
      simpa only [e.right_inv hx] using hdi
    have hl : (e.symm ∘ e) =ᶠ[nhds (e.symm x)] id := e.eventually_left_inverse' hx
    have h := fderiv_comp (e.symm x) hdi' hde
    rw [hl.fderiv_eq, fderiv_id, e.right_inv hx] at h
    exact congrArg (fun L : E →L[𝕜] E => L u) h.symm
  have h := hi.fderiv_fderiv_comp_apply he v w
  have hr : (e ∘ e.symm) =ᶠ[nhds x] id := e.eventually_right_inverse hx
  have hz := (hr.fderiv (𝕜 := 𝕜)).fderiv_eq (𝕜 := 𝕜)
  have hid : fderiv 𝕜 (id : F → F) = fun _ => ContinuousLinearMap.id 𝕜 F :=
    funext fun _ => fderiv_id
  rw [hz, hid, fderiv_const_apply] at h
  have hi0 := congrArg (fderiv 𝕜 e.symm x) h
  simp only [zero_apply, map_zero, map_add, hleft] at hi0
  exact eq_neg_of_add_eq_zero_left hi0.symm

/-- The inverse Hessian is bounded by the original Hessian times the cube of
the inverse derivative norm. -/
theorem norm_fderiv_fderiv_symm_le (e : OpenPartialHomeomorph E F) {x : F}
    (hx : x ∈ e.target) (he : ContDiffAt 𝕜 2 e (e.symm x))
    (hi : ContDiffAt 𝕜 2 e.symm x) :
    ‖fderiv 𝕜 (fderiv 𝕜 e.symm) x‖ ≤
      ‖fderiv 𝕜 (fderiv 𝕜 e) (e.symm x)‖ * ‖fderiv 𝕜 e.symm x‖ ^ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [e.fderiv_fderiv_symm_apply hx he hi, norm_neg]
  calc
    _ ≤ ‖fderiv 𝕜 e.symm x‖ *
        ‖fderiv 𝕜 (fderiv 𝕜 e) (e.symm x)
          (fderiv 𝕜 e.symm x v) (fderiv 𝕜 e.symm x w)‖ := le_opNorm _ _
    _ ≤ ‖fderiv 𝕜 e.symm x‖ *
        (‖fderiv 𝕜 (fderiv 𝕜 e) (e.symm x)‖ *
          (‖fderiv 𝕜 e.symm x‖ * ‖v‖) * (‖fderiv 𝕜 e.symm x‖ * ‖w‖)) := by
      gcongr
      apply (le_opNorm₂ _ _ _).trans
      gcongr
      · exact le_opNorm _ _
      · exact le_opNorm _ _
    _ = _ := by ring

end OpenPartialHomeomorph

namespace Homeomorph

/-- The second derivative of a twice differentiable inverse, evaluated on vectors. -/
theorem fderiv_fderiv_symm_apply (e : E ≃ₜ F)
    (he : ContDiff 𝕜 2 e) (hi : ContDiff 𝕜 2 e.symm) (x v w : F) :
    fderiv 𝕜 (fderiv 𝕜 e.symm) x v w =
      - fderiv 𝕜 e.symm x
        (fderiv 𝕜 (fderiv 𝕜 e) (e.symm x)
          (fderiv 𝕜 e.symm x v) (fderiv 𝕜 e.symm x w)) :=
  e.toOpenPartialHomeomorph.fderiv_fderiv_symm_apply (Set.mem_univ x)
    he.contDiffAt hi.contDiffAt v w

/-- The inverse Hessian is bounded by the original Hessian times the cube of
the inverse derivative norm. -/
theorem norm_fderiv_fderiv_symm_le (e : E ≃ₜ F)
    (he : ContDiff 𝕜 2 e) (hi : ContDiff 𝕜 2 e.symm) (x : F) :
    ‖fderiv 𝕜 (fderiv 𝕜 e.symm) x‖ ≤
      ‖fderiv 𝕜 (fderiv 𝕜 e) (e.symm x)‖ * ‖fderiv 𝕜 e.symm x‖ ^ 3 :=
  e.toOpenPartialHomeomorph.norm_fderiv_fderiv_symm_le (Set.mem_univ x)
    he.contDiffAt hi.contDiffAt

end Homeomorph

/-- Taking the second derivative commutes with pairing, using only local regularity. -/
theorem ContDiffAt.fderiv_fderiv_prodMk_apply {f : E → F} {g : E → G} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (fun y => (f y, g y))) x v w =
      (fderiv 𝕜 (fderiv 𝕜 f) x v w, fderiv 𝕜 (fderiv 𝕜 g) x v w) := by
  have hDdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hprod := hf.prodMk hg
  have hDprod := (hprod.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfun : (fun y => fderiv 𝕜 (fun z => (f z, g z)) y w) =ᶠ[nhds x]
      fun y => (fderiv 𝕜 f y w, fderiv 𝕜 g y w) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hfy hgy
    rw [(hfy.differentiableAt (by norm_num)).fderiv_prodMk
      (hgy.differentiableAt (by norm_num))]
    rfl
  have h := congrArg (fun L : E →L[𝕜] F × G => L v) hfun.fderiv_eq
  rw [fderiv_clm_apply hDprod (differentiableAt_const w),
    (hDdf.clm_apply (differentiableAt_const w)).fderiv_prodMk
      (hDdg.clm_apply (differentiableAt_const w)),
    fderiv_clm_apply hDdf (differentiableAt_const w),
    fderiv_clm_apply hDdg (differentiableAt_const w)] at h
  simpa using h

/-- Taking the second derivative commutes with forming a pair of functions. -/
theorem fderiv_fderiv_prodMk_apply {f : E → F} {g : E → G}
    (hf : ContDiff 𝕜 2 f) (hg : ContDiff 𝕜 2 g) (x v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (fun y => (f y, g y))) x v w =
      (fderiv 𝕜 (fderiv 𝕜 f) x v w, fderiv 𝕜 (fderiv 𝕜 g) x v w) :=
  hf.contDiffAt.fderiv_fderiv_prodMk_apply hg.contDiffAt v w

/-- Adding the identity leaves the second derivative unchanged, locally. -/
theorem ContDiffAt.fderiv_fderiv_id_add {f : E → E} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) :
    fderiv 𝕜 (fderiv 𝕜 (fun y => y + f y)) x = fderiv 𝕜 (fderiv 𝕜 f) x := by
  have hfun : fderiv 𝕜 (fun y => y + f y) =ᶠ[nhds x]
      fun y => ContinuousLinearMap.id 𝕜 E + fderiv 𝕜 f y := by
    filter_upwards [hf.eventually (by norm_num)] with y hfy
    simpa only [id_eq, fderiv_id] using
      fderiv_fun_add (differentiableAt_id (𝕜 := 𝕜) (x := y))
        (hfy.differentiableAt (by norm_num))
  rw [hfun.fderiv_eq, fderiv_const_add]

/-- Adding the identity leaves the second derivative unchanged. -/
theorem fderiv_fderiv_id_add {f : E → E} (hf : ContDiff 𝕜 2 f) (x : E) :
    fderiv 𝕜 (fderiv 𝕜 (fun y => y + f y)) x = fderiv 𝕜 (fderiv 𝕜 f) x :=
  hf.contDiffAt.fderiv_fderiv_id_add

/-- Postcomposition by a continuous linear map multiplies the Hessian norm by
at most the operator norm, with no additional first-derivative term. -/
theorem ContDiffAt.norm_fderiv_fderiv_clm_comp_le {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (L : F →L[𝕜] G) :
    ‖fderiv 𝕜 (fderiv 𝕜 (L ∘ f)) x‖ ≤ ‖L‖ * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ := by
  have h := hf.norm_fderiv_fderiv_comp_le L.contDiff.contDiffAt
  have hL : fderiv 𝕜 L = fun _ => L := funext fun _ => L.fderiv
  simpa only [hL, fderiv_const_apply, ContinuousLinearMap.opNorm_zero,
    zero_mul, add_zero] using h

/-- Adding a fixed continuous linear map contributes no Hessian, even when the
source and target spaces differ. -/
theorem ContDiffAt.fderiv_fderiv_clm_add {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (L : E →L[𝕜] F) :
    fderiv 𝕜 (fderiv 𝕜 (fun y => L y + f y)) x = fderiv 𝕜 (fderiv 𝕜 f) x := by
  have he : fderiv 𝕜 (fun y => L y + f y) =ᶠ[nhds x]
      fun y => L + fderiv 𝕜 f y := by
    filter_upwards [hf.eventually (by norm_num)] with y hfy
    rw [fderiv_fun_add L.differentiableAt (hfy.differentiableAt (by norm_num)), L.fderiv]
  rw [he.fderiv_eq, fderiv_const_add]
