/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # One inverse in the actual tangent projection

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

open Set
open scoped ContDiff
noncomputable section

namespace InnerProductSpace

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection onto the actual tangent range gives a single local coordinate
inverse in which the immersion has an isometric derivative at the origin. -/
theorem exists_tangentProjection_coordinates
    {F : P → E} {a : P} (hF : ContDiffAt ℝ 1 F a)
    (hA : Function.Injective (fderiv ℝ F a)) :
    let T : Submodule ℝ E := (fderiv ℝ F a).toLinearMap.range
    ∃ e : OpenPartialHomeomorph P T,
      (∀ x, e x = T.orthogonalProjectionOnto (F x - F a)) ∧
      a ∈ e.source ∧ (0 : T) ∈ e.target ∧ e.symm 0 = a ∧
      ContDiffAt ℝ 1 e.symm 0 ∧
      (∀ v ∈ e.target,
        T.orthogonalProjectionOnto (F (e.symm v) - F a) = v) ∧
      ContDiffAt ℝ 1 (fun v => F (e.symm v)) 0 ∧
      HasFDerivAt (fun v => F (e.symm v)) T.subtypeL 0 ∧
      (∀ v : T, ‖fderiv ℝ (fun w => F (e.symm w)) 0 v‖ = ‖v‖) := by
  let A : P →L[ℝ] E := fderiv ℝ F a
  let T : Submodule ℝ E := A.toLinearMap.range
  let B : P ≃L[ℝ] T :=
    (LinearEquiv.ofInjective A.toLinearMap hA).toContinuousLinearEquiv
  let H : P → T := fun x => T.orthogonalProjectionOnto (F x - F a)
  have hHa : H a = 0 := by simp [H]
  have hH : ContDiffAt ℝ 1 H a :=
    T.orthogonalProjectionOnto.contDiff.contDiffAt.comp a
      (hF.sub contDiffAt_const)
  have hDH : T.orthogonalProjectionOnto.comp A = (B : P →L[ℝ] T) := by
    apply ContinuousLinearMap.ext
    intro v
    change T.orthogonalProjectionOnto (B v : E) = B v
    exact T.orthogonalProjectionOnto_mem_subspace_eq_self (B v)
  have hFA : HasFDerivAt F A a :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hHD : HasFDerivAt H (B : P →L[ℝ] T) a := by
    rw [← hDH]
    exact T.orthogonalProjectionOnto.hasFDerivAt.comp a (hFA.sub_const (F a))
  let e : OpenPartialHomeomorph P T := hH.toOpenPartialHomeomorph H hHD one_ne_zero
  have he (x : P) : e x = H x := rfl
  have ha : a ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hHD one_ne_zero
  have hzero : e a = 0 := (he a).trans hHa
  have hz : (0 : T) ∈ e.target := hzero ▸ e.map_source ha
  have hbase : e.symm 0 = a := by rw [← hzero, e.left_inv ha]
  have hiC : ContDiffAt ℝ 1 e.symm 0 := by
    change ContDiffAt ℝ 1 (hH.localInverse hHD one_ne_zero) 0
    rw [← hHa]
    exact hH.to_localInverse hHD one_ne_zero
  have hiD : HasFDerivAt e.symm (B.symm : T →L[ℝ] P) 0 := by
    have hi := (hH.hasStrictFDerivAt' hHD one_ne_zero).to_localInverse.hasFDerivAt
    change HasFDerivAt e.symm (B.symm : T →L[ℝ] P) (H a) at hi
    simpa only [hHa] using hi
  have hFA' : HasFDerivAt F A (e.symm 0) := by rw [hbase]; exact hFA
  have hFC' : ContDiffAt ℝ 1 F (e.symm 0) := by rw [hbase]; exact hF
  have hAB : A.comp (B.symm : T →L[ℝ] P) = T.subtypeL := by
    ext v
    change (B (B.symm v) : E) = (v : E)
    rw [B.apply_symm_apply]
  have hDR : HasFDerivAt (fun v => F (e.symm v)) T.subtypeL 0 := by
    rw [← hAB]
    exact hFA'.comp 0 hiD
  refine ⟨e, he, ha, hz, hbase, hiC, ?_, hFC'.comp 0 hiC, hDR, ?_⟩
  · intro v hv
    exact (he (e.symm v)).symm.trans (e.right_inv hv)
  · intro v
    rw [hDR.fderiv]
    rfl

end InnerProductSpace

end
