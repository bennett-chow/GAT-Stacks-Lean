/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Exact subgroup labels of an orthogonal cocycle

A sufficiently close label in a separated subgroup is unique. If exact
isometry transitions admit such labels, the labels inherit the exact cocycle
law. For continuous families the labels are locally constant. This does not
require finite dimension or finiteness of the subgroup.
-/

noncomputable section
namespace Subgroup
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (J : Subgroup (E ≃ₗᵢ[𝕜] E)) {δ ε : ℝ}
  (hsep : ∀ a b : J, a ≠ b → δ ≤ ‖(a : E →L[𝕜] E) - (b : E →L[𝕜] E)‖)

include hsep in
/-- A separated subgroup has at most one label within a strict error smaller
than half its separation. All distances are the existing operator norm. -/
theorem eq_of_near_isometry (hsmall : 2 * ε ≤ δ) (T : E ≃ₗᵢ[𝕜] E) (a b : J)
    (ha : ‖(T : E →L[𝕜] E) - (a : E →L[𝕜] E)‖ < ε)
    (hb : ‖(T : E →L[𝕜] E) - (b : E →L[𝕜] E)‖ < ε) : a = b := by
  by_contra hab
  have hs := hsep a b hab
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (a : E →L[𝕜] E) (T : E →L[𝕜] E) (b : E →L[𝕜] E)
  rw [norm_sub_rev (a : E →L[𝕜] E) (T : E →L[𝕜] E)] at ht
  linarith

private theorem norm_isometry_mul_sub_mul_le (A B a b : E ≃ₗᵢ[𝕜] E) :
    ‖((A * B : E ≃ₗᵢ[𝕜] E) : E →L[𝕜] E) - ((a * b : E ≃ₗᵢ[𝕜] E) : E →L[𝕜] E)‖ ≤
      ‖(A : E →L[𝕜] E) - (a : E →L[𝕜] E)‖ +
        ‖(B : E →L[𝕜] E) - (b : E →L[𝕜] E)‖ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((A : E →L[𝕜] E).comp (B : E →L[𝕜] E))
    ((A : E →L[𝕜] E).comp (b : E →L[𝕜] E))
    ((a : E →L[𝕜] E).comp (b : E →L[𝕜] E))
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv] at ht
  exact ht.trans_eq (add_comm _ _)

include hsep in
/-- Three errors below a subgroup's separation force the exact product law
for the nearby labels. The product convention is ordinary composition. -/
theorem mul_eq_of_near_isometry (hsmall : 3 * ε ≤ δ)
    (A B C : E ≃ₗᵢ[𝕜] E) (hC : A * B = C) (a b c : J)
    (ha : ‖(A : E →L[𝕜] E) - (a : E →L[𝕜] E)‖ < ε)
    (hb : ‖(B : E →L[𝕜] E) - (b : E →L[𝕜] E)‖ < ε)
    (hc : ‖(C : E →L[𝕜] E) - (c : E →L[𝕜] E)‖ < ε) : a * b = c := by
  by_contra hab
  have hs := hsep (a * b) c hab
  have hp := norm_isometry_mul_sub_mul_le A B (a : E ≃ₗᵢ[𝕜] E) (b : E ≃ₗᵢ[𝕜] E)
  rw [hC] at hp
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((a * b : J) : E →L[𝕜] E) (C : E →L[𝕜] E) (c : E →L[𝕜] E)
  rw [norm_sub_rev ((a * b : J) : E →L[𝕜] E) (C : E →L[𝕜] E)] at ht
  change ‖(C : E →L[𝕜] E) - ((a * b : J) : E →L[𝕜] E)‖ ≤ _ at hp
  linarith

include hsep in
/-- Labels of an exact isometry cocycle form an exact subgroup cocycle.
The hypotheses concern actual transitions and their approximation, not the
corrected product law. Distinct indices are retained even if frames coincide. -/
theorem exists_near_isometryCocycle {β : Type*} (hsmall : 3 * ε ≤ δ)
    (T : β → β → E ≃ₗᵢ[𝕜] E)
    (htrans : ∀ x y z, T y z * T x y = T x z)
    (hnear : ∀ x y, ∃ a : J, ‖(T x y : E →L[𝕜] E) - (a : E →L[𝕜] E)‖ < ε) :
    ∃ L : β → β → J,
      (∀ x y, ‖(T x y : E →L[𝕜] E) - (L x y : E →L[𝕜] E)‖ < ε) ∧
      (∀ x y z, L y z * L x y = L x z) ∧ (∀ x, L x x = 1) := by
  classical
  choose L hL using hnear
  have hprod (x y z : β) : L y z * L x y = L x z :=
    J.mul_eq_of_near_isometry hsep hsmall _ _ _ (htrans x y z) _ _ _
      (hL y z) (hL x y) (hL x z)
  refine ⟨L, hL, hprod, ?_⟩
  intro x
  exact mul_left_cancel ((hprod x x x).trans (mul_one (L x x)).symm)

include hsep in
/-- A close subgroup label of a continuous operator family is locally
constant. This uses uniqueness of the nearby label, not an assumed topology
or continuity on the label function. -/
theorem isLocallyConstant_of_near_isometry {X : Type*} [TopologicalSpace X]
    (hsmall : 2 * ε ≤ δ) (T : X → E ≃ₗᵢ[𝕜] E)
    (hT : Continuous (fun x => (T x : E →L[𝕜] E))) (L : X → J)
    (hL : ∀ x, ‖(T x : E →L[𝕜] E) - (L x : E →L[𝕜] E)‖ < ε) :
    IsLocallyConstant L := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro a
  have heq : L ⁻¹' {a} = {x | ‖(T x : E →L[𝕜] E) - (a : E →L[𝕜] E)‖ < ε} := by
    ext x
    constructor
    · intro hx
      have hh : L x = a := hx
      change ‖(T x : E →L[𝕜] E) - (a : E →L[𝕜] E)‖ < ε
      simpa only [hh] using hL x
    · intro hx
      exact J.eq_of_near_isometry hsep hsmall (T x) (L x) a (hL x) hx
  rw [heq]
  exact isOpen_lt (hT.sub continuous_const).norm continuous_const

end Subgroup
