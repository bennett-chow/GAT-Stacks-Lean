/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Affine dual witnesses for finite convex cost problems -/

namespace Convex
open Set
open scoped BigOperators
/-- A finite cost problem with a feasible barycenter admits an affine dual witness above
every strict lower bound on the feasible costs. Costs may have either sign. -/
theorem exists_affine_minorant_of_finite_cost_gt
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ι → E) (c : ι → ℝ) (b : E) (z : ℝ)
    (hfeas : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • x i) = b)
    (hcost : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i • x i) = b → z < ∑ i, w i * c i) :
    ∃ (f : E →L[ℝ] ℝ) (a : ℝ),
      (∀ i, f (x i) + a ≤ c i) ∧ z < f b + a := by
  classical
  let S : Set (ι → ℝ) := range (fun w : Convexity.StdSimplex ℝ ι => (w.weights : ι → ℝ))
  have hmem (w : ι → ℝ) : w ∈ S ↔ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 := by
    simp [S, Convexity.StdSimplex.range_toFun_comp_weights]
  have hSc : IsCompact S := isCompact_range (by
    apply continuous_pi
    intro i
    exact Convexity.StdSimplex.continuous_weights_apply ℝ i)
  have hSv : Convex ℝ S := by
    intro v hv w hw a d ha hd had
    rw [hmem] at hv hw ⊢
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hv.1 i)) (mul_nonneg hd (hw.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hv.2, hw.2, mul_one]
      exact had
  let T : (ι → ℝ) →ₗ[ℝ] E × ℝ :=
    { toFun := fun w => (∑ i, w i • x i, ∑ i, w i * c i)
      map_add' := by
        intro v w
        ext <;> simp [add_smul, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a w
        ext <;> simp [Finset.smul_sum, smul_smul, Finset.mul_sum, mul_assoc] }
  have hTc : Continuous T := by
    change Continuous (fun w : ι → ℝ => (∑ i, w i • x i, ∑ i, w i * c i))
    fun_prop
  have hnot : (b,z) ∉ T '' S := by
    rintro ⟨w,hw,heq⟩
    have hb : (∑ i, w i • x i) = b := congrArg Prod.fst heq
    have hz : (∑ i, w i * c i) = z := congrArg Prod.snd heq
    have hh := hcost w ((hmem w).1 hw).1 ((hmem w).1 hw).2 hb
    linarith
  obtain ⟨L,u,hpoint,himage⟩ := geometric_hahn_banach_point_closed
    (hSv.linear_image T) (hSc.image hTc).isClosed hnot
  let k : ℝ := L (0,1)
  have hsplit (y : E) (t : ℝ) : L (y,t) = L (y,0) + t*k := by
    have heq : (y,t) = (y,0) + t • (0,1) := by ext <;> simp
    rw [heq, map_add, map_smul]
    rfl
  obtain ⟨w,hw0,hw1,hwb⟩ := hfeas
  have h0 := himage (T w) ⟨w,(hmem w).2 ⟨hw0,hw1⟩,rfl⟩
  have hTw : T w = (b, ∑ i, w i * c i) := by
    change (∑ i, w i • x i, ∑ i, w i * c i) = _
    rw [hwb]
  rw [hTw, hsplit] at h0
  rw [hsplit] at hpoint
  have hk : 0 < k := by
    have hc := hcost w hw0 hw1 hwb
    nlinarith
  let L₀ : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let f : E →L[ℝ] ℝ := k⁻¹ • (-L₀)
  let a : ℝ := u / k
  have hf (y : E) : f y + a = (u - L (y,0)) / k := by
    simp only [f,a,L₀,smul_apply,neg_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,smul_eq_mul]
    ring
  refine ⟨f,a,?_,?_⟩
  · intro i
    have hiS : Pi.single i (1 : ℝ) ∈ S := by
      rw [hmem]
      constructor
      · intro j
        simp only [Pi.single_apply]
        split_ifs <;> positivity
      · simp
    have hiT : T (Pi.single i (1 : ℝ)) = (x i,c i) := by
      simp [T, Pi.single_apply]
    have hi := himage (T (Pi.single i (1 : ℝ))) ⟨_,hiS,rfl⟩
    rw [hiT,hsplit] at hi
    rw [hf, div_le_iff₀ hk]
    linarith
  · rw [hf, lt_div_iff₀ hk]
    linarith
end Convex
