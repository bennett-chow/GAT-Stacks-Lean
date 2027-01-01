import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-! Determinant-coordinate evaluation of the genuine normalized paired wedge. -/
noncomputable section
open scoped Matrix
namespace ContinuousAlternatingMap

private theorem sum_det_single_smul {n N : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup N] [Module ℝ N] (f : (n → n) → N) :
    ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • f σ =
      ∑ a : n → n, Matrix.det (Matrix.of (fun i => Pi.single (a i) (1 : ℝ))) • f a := by
  classical
  apply Fintype.sum_of_injective (fun σ : Equiv.Perm n => (σ : n → n))
    Equiv.coe_fn_injective
  · intro a ha
    have hn : ¬Function.Injective a := by
      intro hi
      apply ha
      exact ⟨Equiv.ofBijective a ((Finite.injective_iff_bijective).mp hi), rfl⟩
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
    have hz : Matrix.det (Matrix.of (fun i => Pi.single (a i) (1 : ℝ))) = 0 :=
      Matrix.det_zero_of_row_eq hne (congrArg (fun z => Pi.single z (1 : ℝ)) hij)
    rw [hz, zero_smul]
  · intro σ
    have hm : Matrix.of (fun i => Pi.single (σ i) (1 : ℝ)) =
        (1 : Matrix n n ℝ).submatrix σ id := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hm, Matrix.det_permute, Matrix.det_one, mul_one]
    simp only [Units.smul_def, Int.cast_smul_eq_zsmul]

variable {E F₁ F₂ F₃ : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃]
  [IsTopologicalAddGroup F₃] [ContinuousSMul ℝ F₃]

/-- In every degree the genuine paired wedge is the determinant-weighted coordinate
sum divided by the two input factorials. Repeated-index terms vanish by determinant
alternation, so no injectivity restriction is needed in the sum. -/
theorem pairedWedge_apply_eq_sum_det {k l : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y => μ x y))
    (φ : E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂)
    (v : Fin (k + l) → E) :
    pairedWedge μ hμ φ ψ v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) •
        ∑ a : Fin (k + l) → Fin (k + l),
          Matrix.det (Matrix.of (fun i => Pi.single (a i) (1 : ℝ))) •
            μ (φ (fun i => v (a (Fin.castAdd l i))))
              (ψ (fun j => v (a (Fin.natAdd k j)))) := by
  rw [pairedWedge_apply]
  apply congrArg (fun z : F₃ => (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) • z)
  exact sum_det_single_smul (fun a : Fin (k + l) → Fin (k + l) =>
    μ (φ (fun i => v (a (Fin.castAdd l i)))) (ψ (fun j => v (a (Fin.natAdd k j)))))

/-- The genuine wedge of two two-forms has the exact one-quarter determinant
normalization in four ordered tangent vectors. The coefficient pairing need not commute. -/
theorem pairedWedge_apply_two_two (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y => μ x y))
    (φ : E [⋀^Fin 2]→L[ℝ] F₁) (ψ : E [⋀^Fin 2]→L[ℝ] F₂) (v : Fin 4 → E) :
    pairedWedge μ hμ φ ψ v = (1 / 4 : ℝ) •
      ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        (Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] : ℝ) •
          μ (φ ![v i, v j]) (ψ ![v k, v l]) := by
  rw [pairedWedge_apply_eq_sum_det]
  norm_num only [show ((2 : ℕ).factorial : ℝ) = 2 from by norm_num,
    show (2 : ℝ) * 2 = 4 from by norm_num, one_div]
  apply congrArg (fun z : F₃ => (1 / 4 : ℝ) • z)
  let e : (Fin 4 → Fin 4) ≃ (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
    { toFun := fun a => ((a 2, a 3), (a 0, a 1))
      invFun := fun a => ![a.2.1, a.2.2, a.1.1, a.1.2]
      left_inv := by intro a; funext i; fin_cases i <;> rfl
      right_inv := by intro a; rfl }
  have hs := Fintype.sum_equiv e
    (fun a => Matrix.det (Matrix.of (fun i => Pi.single (a i) (1 : ℝ))) •
      μ (φ (fun i => v (a (Fin.castAdd 2 i)))) (ψ (fun j => v (a (Fin.natAdd 2 j)))))
    (fun a => (Matrix.det ![Pi.single a.2.1 1, Pi.single a.2.2 1,
        Pi.single a.1.1 1, Pi.single a.1.2 1] : ℝ) •
      μ (φ ![v a.2.1, v a.2.2]) (ψ ![v a.1.1, v a.1.2])) (by
        intro a
        apply congrArg₂ (fun (r : ℝ) (z : F₃) => r • z)
        · apply congrArg Matrix.det
          ext i j
          fin_cases i <;> rfl
        · apply congrArg₂ (fun b c => μ b c)
          · apply congrArg φ
            funext i; fin_cases i <;> rfl
          · apply congrArg ψ
            funext i; fin_cases i <;> rfl)
  simpa only [Fintype.sum_prod_type] using hs

end ContinuousAlternatingMap
