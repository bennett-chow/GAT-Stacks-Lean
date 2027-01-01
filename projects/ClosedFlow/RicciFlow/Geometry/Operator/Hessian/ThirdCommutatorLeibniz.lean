/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.ThirdCommutatorRicci

/-!
# The derivative of the Ricci identity for a covariant 2-tensor

For a covariant 2-tensor field `B`, the Ricci identity
`∇²B(X, Y, c, d) - ∇²B(Y, X, c, d) =
  -Σ_l Rm(X, Y, c, e_l) B(e_l, d) - Σ_l Rm(X, Y, d, e_l) B(c, e_l)`
expresses `ricciSwapField g 2 B` as a sum of metric traces of slot permutations of `Rm ⊗ B`
(`ricciSwapField_two_eq`). The Leibniz rule then bounds its covariant derivative:

* `sqrt_normSq_covStep_rsTerm_le`, `sqrt_normSq_covStep_ricciSwapField_two_le`:
  `|∇ ricciSwapField B| ≤ 2 n^(7/2) (|∇Rm| |B| + |Rm| |∇B|)`.
-/

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open Set
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.ThirdCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

/-- The slots of `Rm(X, Y, c, l) B(l', d)` inside `(l, l', X, Y, c, d)`. -/
def rsPerm1 : Fin (4 + 2) ≃ Fin (4 + 2) where
  toFun := ![2, 3, 4, 0, 1, 5]
  invFun := ![3, 4, 0, 1, 2, 5]
  left_inv := by decide
  right_inv := by decide

/-- The slots of `Rm(X, Y, d, l) B(c, l')` inside `(l, l', X, Y, c, d)`. -/
def rsPerm2 : Fin (4 + 2) ≃ Fin (4 + 2) where
  toFun := ![2, 3, 5, 0, 4, 1]
  invFun := ![3, 5, 0, 1, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- The metric trace of a slot permutation of `Rm ⊗ B`. -/
def rsTerm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2) (e : Fin (4 + 2) ≃ Fin (4 + 2)) :
    TF 4 :=
  metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
    (tensor0SFieldProduct (∞ : WithTop ℕ∞) (metricRm04 g) B))

theorem rsTerm_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2)
    (e : Fin (4 + 2) ≃ Fin (4 + 2)) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (u : Fin 4 → TangentSpace 𝓘(ℝ, E) x) :
    rsTerm g B e x u = ∑ l, metricRm04 g x
        (fun i => (Fin.cons (b l) (Fin.cons (b l) u) : Fin (4 + 2) → _) (e (Fin.castAdd 2 i))) *
      B x (fun j =>
        (Fin.cons (b l) (Fin.cons (b l) u) : Fin (4 + 2) → _) (e (Fin.natAdd 4 j))) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal g b hON
  rw [rsTerm, metricTraceFirstTwoField_apply_basis g _ x b _ hinv]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact domDomCongr_product_apply _ _ e x _

/-- **The Ricci identity for a 2-tensor as a field identity.** -/
theorem ricciSwapField_two_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2) :
    ricciSwapField g 2 B = (-1 : ℝ) • (rsTerm g B rsPerm1 + rsTerm g B rsPerm2) := by
  classical
  refine DFunLike.ext _ _ fun x => tensor0SSpace_ext 4 x fun v => ?_
  obtain ⟨b, hON⟩ := exists_orthonormal_basis g x
  have hv : v = Fin.cons (v 0) (Fin.cons (v 1) (fun q : Fin 2 => v q.succ.succ)) := by
    funext a
    exact Fin.cases rfl (fun a => Fin.cases rfl (fun q => rfl) a) a
  rw [hv, ricciSwapField_apply_basis g B x b hON, ContMDiffSection.coe_smul, Pi.smul_apply,
    Tensor0SSpace.smul_apply, ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    rsTerm_apply g B _ x b hON, rsTerm_apply g B _ x b hON, Fin.sum_univ_two, smul_eq_mul]
  set r : Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun q => v q.succ.succ
  have e1 : ∀ l, (fun i => (Fin.cons (b l) (Fin.cons (b l) (Fin.cons (v 0) (Fin.cons (v 1) r))) :
      Fin (4 + 2) → _) (rsPerm1 (Fin.castAdd 2 i))) = vec4 (v 0) (v 1) (r 0) (b l) := by
    intro l; funext i; fin_cases i <;> rfl
  have e2 : ∀ l, (fun j => (Fin.cons (b l) (Fin.cons (b l) (Fin.cons (v 0) (Fin.cons (v 1) r))) :
      Fin (4 + 2) → _) (rsPerm1 (Fin.natAdd 4 j))) = Function.update r 0 (b l) := by
    intro l; funext j; fin_cases j <;> rfl
  have e3 : ∀ l, (fun i => (Fin.cons (b l) (Fin.cons (b l) (Fin.cons (v 0) (Fin.cons (v 1) r))) :
      Fin (4 + 2) → _) (rsPerm2 (Fin.castAdd 2 i))) = vec4 (v 0) (v 1) (r 1) (b l) := by
    intro l; funext i; fin_cases i <;> rfl
  have e4 : ∀ l, (fun j => (Fin.cons (b l) (Fin.cons (b l) (Fin.cons (v 0) (Fin.cons (v 1) r))) :
      Fin (4 + 2) → _) (rsPerm2 (Fin.natAdd 4 j))) = Function.update r 1 (b l) := by
    intro l; funext j; fin_cases j <;> rfl
  simp only [e1, e2, e3, e4]
  ring

/-- **The Leibniz bound** for one term of the Ricci identity. -/
theorem sqrt_normSq_covStep_rsTerm_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2)
    (e : Fin (4 + 2) ≃ Fin (4 + 2)) (x : M) :
    Real.sqrt (normSq0S g x 5 (covStep g 4 (rsTerm g B e) x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 7) *
        (curvDerivNorm 1 g x * Real.sqrt (normSq0S g x 2 (B x)) +
          curvDerivNorm 0 g x * Real.sqrt (normSq0S g x 3 (covStep g 2 B x))) := by
  set P := tensor0SFieldProduct (∞ : WithTop ℕ∞) (metricRm04 g) B with hP
  set C := covStep g (4 + 2) (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e P) with hC
  rw [rsTerm, covStep_metricTrace, metricTraceFirstTwoField_apply, ← hP, ← hC]
  have h1 := trace_normSq_rank_le g ((Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
    (traceShiftEquiv 4) C) x)
  have h2 : normSq0S g x (4 + 1 + 2) ((Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (traceShiftEquiv 4) C) x) = normSq0S g x (4 + 2 + 1) (covStep g (4 + 2) P x) := by
    rw [Tensor0SField.domDomCongr_apply, normSq0S_domDomCongr', hC,
      covStep_domDomCongr_frontExtend, Tensor0SField.domDomCongr_apply, normSq0S_domDomCongr']
  have h3 : Real.sqrt (normSq0S g x (4 + 2 + 1) (covStep g (4 + 2) P x)) ≤
      curvDerivNorm 1 g x * Real.sqrt (normSq0S g x 2 (B x)) +
        curvDerivNorm 0 g x * Real.sqrt (normSq0S g x 3 (covStep g 2 B x)) := by
    rw [hP, covStep_product, ContMDiffSection.coe_add, Pi.add_apply]
    refine (sqrt_normSq0S_add_le g x _ _ _).trans_eq ?_
    rw [Tensor0SField.domDomCongr_apply, Tensor0SField.domDomCongr_apply,
      normSq0S_domDomCongr', normSq0S_domDomCongr', normSq0S_product', normSq0S_product',
      Real.sqrt_mul (normSq0S_nonneg _ _ _ _), Real.sqrt_mul (normSq0S_nonneg _ _ _ _),
      curvDerivNorm_one_eq, curvDerivNorm_zero_eq]
  have h4 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (by positivity), h2] at h4
  refine h4.trans ?_
  exact mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)

/-- **The Leibniz bound for the Ricci identity of a 2-tensor**:
`|∇ ricciSwapField B| ≤ 2 n^(7/2) (|∇Rm| |B| + |Rm| |∇B|)`. -/
theorem sqrt_normSq_covStep_ricciSwapField_two_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (B : TF 2) (x : M) :
    Real.sqrt (normSq0S g x 5 (covStep g 4 (ricciSwapField g 2 B) x)) ≤
      2 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 7) *
        (curvDerivNorm 1 g x * Real.sqrt (normSq0S g x 2 (B x)) +
          curvDerivNorm 0 g x * Real.sqrt (normSq0S g x 3 (covStep g 2 B x))) := by
  rw [ricciSwapField_two_eq, covStep_smul, covStep_add, ContMDiffSection.coe_smul,
    Pi.smul_apply, normSq0S_smul, ContMDiffSection.coe_add, Pi.add_apply, neg_one_sq, one_mul]
  refine (sqrt_normSq0S_add_le g x _ _ _).trans ?_
  have h1 := sqrt_normSq_covStep_rsTerm_le g B rsPerm1 x
  have h2 := sqrt_normSq_covStep_rsTerm_le g B rsPerm2 x
  linarith

end RicciFlow.Geometry.ThirdCommutator
