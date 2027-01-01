/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Inverse.FiniteScalarSubmersion
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Scalar flattening with identity derivative at the basepoint

Normalizing the submersion chart by its actual derivative gives arbitrarily
small local distortion. This is the local input for sharp C1 tube estimates.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology NNReal
namespace RicciFlow.Analysis

/-- A regular C1 scalar function can be flattened by a local C1 chart whose
actual derivative at the basepoint is the identity. The original derivative
is the linear defining function on the target. -/
theorem exists_identity_derivative_scalar_flattening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {U : Set E} {x : E}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hx : x ∈ U)
    (hdf : fderiv ℝ f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ E) x ∧
      (∀ y, (fderiv ℝ f x) (e y) = f y) := by
  let L := fderiv ℝ f x
  have hsplit := scalar_hasRightInverse_of_ne_zero hdf
  let R := hsplit.rightInverse
  have hR : Function.RightInverse R L := hsplit.rightInverse_rightInverse
  let P := L.projKerOfRightInverse R hR
  let A := ContinuousLinearEquiv.equivOfRightInverse L R hR
  let G : E → E := fun y => A.symm (f y, P y)
  have hG : ContDiffOn ℝ 1 G U := A.symm.contDiff.comp_contDiffOn
    (hf.prodMk P.contDiff.contDiffOn)
  have hd : HasFDerivAt f L x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hpair : HasFDerivAt (fun y => (f y, P y)) (A : E →L[ℝ] ℝ × L.ker) x :=
    hd.prodMk P.hasFDerivAt
  have hGd : HasFDerivAt G (ContinuousLinearMap.id ℝ E) x := by
    have hh := A.symm.hasFDerivAt.comp x hpair
    have hid : (A.symm : (ℝ × L.ker) →L[ℝ] E).comp (A : E →L[ℝ] ℝ × L.ker) =
        ContinuousLinearMap.id ℝ E := by
      ext y
      exact A.symm_apply_apply y
    rw [hid] at hh
    exact hh
  obtain ⟨e, hxe, heU, he, hei, heq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero
      (A := ContinuousLinearEquiv.refl ℝ E) one_ne_zero hG hU hx hGd
  have hfun : (e : E → E) = G := funext heq
  refine ⟨e, hxe, heU, he, hei, ?_, ?_⟩
  · rw [hfun]
    exact hGd
  · intro y
    rw [heq]
    have hh := congrArg Prod.fst (A.apply_symm_apply (f y, P y))
    exact hh

/-- An identity-derivative chart has any prescribed Lipschitz constant above
one on a sufficiently small neighborhood, without a uniformity assumption. -/
theorem exists_lipschitzOnWith_of_identity_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) x)
    {K : ℝ≥0} (hK : 1 < K) : ∃ V ∈ 𝓝 x, LipschitzOnWith K f V := by
  apply hf.exists_lipschitzOnWith_of_nnnorm_lt K
  rw [hd.fderiv]
  have hh : ‖ContinuousLinearMap.id ℝ E‖ ≤ (1 : ℝ) := ContinuousLinearMap.norm_id_le
  exact lt_of_le_of_lt (by exact_mod_cast hh) hK

/-- Both directions of an identity-derivative C1 chart have any fixed
Lipschitz constant above one after restricting to one common open neighborhood. -/
theorem exists_common_neighborhood_almost_isometric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E E) {x : E} (hx : x ∈ e.source)
    (he : ContDiffOn ℝ 1 e e.source) (hei : ContDiffOn ℝ 1 e.symm e.target)
    (hd : HasFDerivAt e (ContinuousLinearMap.id ℝ E) x)
    {K : ℝ≥0} (hK : 1 < K) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
      LipschitzOnWith K e V ∧ LipschitzOnWith K e.symm (e '' V) := by
  have hxt := e.map_source hx
  have hdi : HasFDerivAt e.symm (ContinuousLinearMap.id ℝ E) (e x) := by
    apply e.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ E) hxt
    rw [e.left_inv hx]
    exact hd
  obtain ⟨V, hV, hL⟩ := exists_lipschitzOnWith_of_identity_derivative
    ((he x hx).contDiffAt (e.open_source.mem_nhds hx)) hd hK
  obtain ⟨W, hW, hLi⟩ := exists_lipschitzOnWith_of_identity_derivative
    ((hei (e x) hxt).contDiffAt (e.open_target.mem_nhds hxt)) hdi hK
  have hN : V ∩ (e.source ∩ e ⁻¹' W) ∈ 𝓝 x :=
    inter_mem hV (inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx).preimage_mem_nhds hW))
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.mp hN
  refine ⟨O, hOo, hxO, fun y hy => (hO hy).2.1,
    hL.mono (fun y hy => (hO hy).1), ?_⟩
  apply hLi.mono
  rintro y ⟨z, hz, rfl⟩
  exact (hO hz).2.2

end RicciFlow.Analysis
