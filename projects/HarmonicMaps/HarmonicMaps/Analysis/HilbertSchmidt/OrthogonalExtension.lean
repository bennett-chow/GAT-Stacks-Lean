/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.HilbertSchmidt
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact Hilbert--Schmidt energy after adjoining an orthogonal direction. -/
open scoped RealInnerProductSpace
noncomputable section
namespace ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Adjoining an orthogonal direction adds its exact Hilbert--Schmidt energy.
The scaled identity includes the zero direction without a division convention. -/
theorem hilbertSchmidtInner_sup_span_singleton_mul_norm_sq
    (A : E →L[ℝ] F) (P : Submodule ℝ E) {v : E} (hvP : v ∈ Pᗮ) :
    (A.comp (P ⊔ Submodule.span ℝ ({v} : Set E)).subtypeL).hilbertSchmidtInner
        (A.comp (P ⊔ Submodule.span ℝ ({v} : Set E)).subtypeL) * ‖v‖ ^ 2 =
      (A.comp P.subtypeL).hilbertSchmidtInner (A.comp P.subtypeL) * ‖v‖ ^ 2 +
        ‖A v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  classical
  let b := stdOrthonormalBasis ℝ P
  let w : E := ‖v‖⁻¹ • v
  let e : Fin (Module.finrank ℝ P + 1) → E :=
    Matrix.vecCons w (fun i => (b i : E))
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
  have hwP : w ∈ Pᗮ := Pᗮ.smul_mem _ hvP
  have hb : Orthonormal ℝ (fun i => (b i : E)) := by
    simpa only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Function.comp_def] using
      b.orthonormal.comp_linearIsometry P.subtypeₗᵢ
  have he : Orthonormal ℝ e := by
    apply orthonormal_vecCons_iff.mpr
    exact ⟨hw, fun i => Submodule.inner_left_of_mem_orthogonal (b i).property hwP, hb⟩
  let Q := Submodule.span ℝ (Set.range e)
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hspanb : Submodule.span ℝ (Set.range fun i => (b i : E)) = P := by
    apply (Submodule.span_range_subtype_eq_top_iff P (fun i => (b i).property)).mp
    exact b.toBasis.span_eq
  have hspanw : Submodule.span ℝ ({w} : Set E) = Submodule.span ℝ ({v} : Set E) :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hvnorm)) v
  have hQeq : Q = P ⊔ Submodule.span ℝ ({v} : Set E) := by
    dsimp only [Q, e]
    rw [Matrix.range_cons, Submodule.span_union, hspanb, hspanw, sup_comm]
  have hbe : Orthonormal ℝ (Module.Basis.span he.linearIndependent) := by
    convert orthonormal_span he using 1
    funext i
    exact Subtype.ext (Module.Basis.coe_span_apply he.linearIndependent i)
  let bQ := (Module.Basis.span he.linearIndependent).toOrthonormalBasis hbe
  have hbQ (i : Fin (Module.finrank ℝ P + 1)) : (bQ i : E) = e i := by
    simp only [bQ, Module.Basis.coe_toOrthonormalBasis, Module.Basis.span_apply]
  let bC := bQ.map (LinearIsometryEquiv.ofEq Q (P ⊔ Submodule.span ℝ ({v} : Set E)) hQeq)
  have hbC (i : Fin (Module.finrank ℝ P + 1)) : (bC i : E) = e i := by
    simp only [bC, OrthonormalBasis.map_apply, LinearIsometryEquiv.coe_ofEq_apply, hbQ]
  have hsum :
      (A.comp (P ⊔ Submodule.span ℝ ({v} : Set E)).subtypeL).hilbertSchmidtInner
          (A.comp (P ⊔ Submodule.span ℝ ({v} : Set E)).subtypeL) =
      ‖A w‖ ^ 2 + (A.comp P.subtypeL).hilbertSchmidtInner (A.comp P.subtypeL) := by
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum bC,
      ContinuousLinearMap.hilbertSchmidtInner_eq_sum b]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      hbC, real_inner_self_eq_norm_sq, e, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hscale : ‖A w‖ ^ 2 * ‖v‖ ^ 2 = ‖A v‖ ^ 2 := by
    simp only [w, map_smul, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg v)]
    field_simp [hvnorm]
  rw [hsum, add_mul, hscale]
  ring

end ContinuousLinearMap
