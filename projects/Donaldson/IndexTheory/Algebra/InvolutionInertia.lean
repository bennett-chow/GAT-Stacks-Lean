import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! # Inertia of the quadratic form induced by a real linear involution -/
noncomputable section
open Module.End

namespace LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem isCompl_eigenspaces_of_involutive (J : Module.End ℝ V)
    (hJ : Function.Involutive J) : IsCompl (eigenspace J 1) (eigenspace J (-1)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hp hn
    have hp' : J x = x := by simpa only [mem_eigenspace_iff, one_smul] using hp
    have hn' : J x = -x := by simpa only [mem_eigenspace_iff, neg_one_smul] using hn
    have hx : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (hp'.symm.trans hn')
    exact (smul_eq_zero.mp hx).resolve_left (by norm_num)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨(1 / 2 : ℝ) • (x + J x), ?_, (1 / 2 : ℝ) • (x - J x), ?_, ?_⟩
    · rw [mem_eigenspace_iff, map_smul, map_add, hJ, one_smul, add_comm]
    · rw [mem_eigenspace_iff, map_smul, map_sub, hJ, neg_one_smul]
      module
    · module

private theorem sigPos_of_complement (Q : QuadraticForm ℝ V) [FiniteDimensional ℝ V]
    (P N : Submodule ℝ V) (hPN : IsCompl P N)
    (hp : (Q.restrict P).PosDef) (hn : ∀ x ∈ N, Q x ≤ 0) :
    sigPos Q = Module.finrank ℝ P := by
  have hlow := le_sigPos_of_posDef Q hp
  have hupp := QuadraticForm.sigPos_add_finrank_le_of_nonpos hn
  have hdim := Submodule.finrank_add_eq_of_isCompl hPN
  omega

/-- The algebraic trace of a real involution is the difference of the
positive and negative eigenspace dimensions. -/
theorem trace_of_involutive [FiniteDimensional ℝ V]
    (J : Module.End ℝ V) (hJ : Function.Involutive J) :
    trace ℝ V J = (Module.finrank ℝ (eigenspace J 1) : ℝ) -
      (Module.finrank ℝ (eigenspace J (-1)) : ℝ) := by
  let P : Module.End ℝ V := (1 / 2 : ℝ) • (1 + J)
  have hp : IsProj (eigenspace J 1) P := by
    constructor
    · intro x
      rw [mem_eigenspace_iff]
      change J ((1 / 2 : ℝ) • (x + J x)) = 1 • ((1 / 2 : ℝ) • (x + J x))
      rw [map_smul, map_add, hJ, one_smul, add_comm]
    · intro x hx
      have he : J x = x := by simpa only [mem_eigenspace_iff, one_smul] using hx
      change (1 / 2 : ℝ) • (x + J x) = x
      rw [he]
      module
  have ht := hp.trace
  have he : trace ℝ V P = (1 / 2 : ℝ) * ((Module.finrank ℝ V : ℝ) + trace ℝ V J) := by
    simp [P, map_smul, map_add, trace_one, mul_add]
  have hd : (Module.finrank ℝ (eigenspace J 1) : ℝ) +
      (Module.finrank ℝ (eigenspace J (-1)) : ℝ) = Module.finrank ℝ V := by
    exact_mod_cast Submodule.finrank_add_eq_of_isCompl (isCompl_eigenspaces_of_involutive J hJ)
  rw [he] at ht
  linarith

/-- Composing a positive definite bilinear form with an involution in its second
argument gives positive index equal to the dimension of the positive eigenspace. -/
theorem sigPos_bilin_comp_of_involutive [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : (BilinMap.toQuadraticMap B).PosDef)
    (J : Module.End ℝ V) (hJ : Function.Involutive J) :
    sigPos (BilinMap.toQuadraticMap (B.compl₂ J)) = Module.finrank ℝ (eigenspace J 1) := by
  apply sigPos_of_complement _ (eigenspace J 1) (eigenspace J (-1))
    (isCompl_eigenspaces_of_involutive J hJ)
  · intro x hx
    have he : J (x : V) = x := by
      simpa only [mem_eigenspace_iff, one_smul] using x.property
    change 0 < B (x : V) (J (x : V))
    rw [he]
    exact hB (x : V) (fun h => hx (Subtype.ext h))
  · intro x hx
    have he : J x = -x := by
      simpa only [mem_eigenspace_iff, neg_one_smul] using hx
    change B x (J x) ≤ 0
    rw [he, map_neg]
    exact neg_nonpos.mpr (hB.nonneg x)

/-- Composing a positive definite bilinear form with an involution gives
negative index equal to the dimension of the negative eigenspace. -/
theorem sigNeg_bilin_comp_of_involutive [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : (BilinMap.toQuadraticMap B).PosDef)
    (J : Module.End ℝ V) (hJ : Function.Involutive J) :
    sigNeg (BilinMap.toQuadraticMap (B.compl₂ J)) = Module.finrank ℝ (eigenspace J (-1)) := by
  change sigPos (-(BilinMap.toQuadraticMap (B.compl₂ J))) = _
  apply sigPos_of_complement _ (eigenspace J (-1)) (eigenspace J 1)
    (isCompl_eigenspaces_of_involutive J hJ).symm
  · intro x hx
    have he : J (x : V) = -(x : V) := by
      simpa only [mem_eigenspace_iff, neg_one_smul] using x.property
    change 0 < -B (x : V) (J (x : V))
    rw [he, map_neg, neg_neg]
    exact hB (x : V) (fun h => hx (Subtype.ext h))
  · intro x hx
    have he : J x = x := by simpa only [mem_eigenspace_iff, one_smul] using hx
    change -B x (J x) ≤ 0
    rw [he]
    exact neg_nonpos.mpr (hB.nonneg x)

end LinearMap
