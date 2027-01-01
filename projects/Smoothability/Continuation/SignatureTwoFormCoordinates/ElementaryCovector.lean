/-
Authors: Jack McCarthy
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! Original determinant construction of elementary continuous covectors. -/

noncomputable section


open scoped BigOperators

namespace ContinuousAlternatingMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {n k : ℕ}

noncomputable def elementaryCovector
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (ι : Fin k → Fin n) :
    E [⋀^Fin k]→L[𝕜] 𝕜 :=
  let φ : E →ₗ[𝕜] (Fin k → 𝕜) := LinearMap.pi (fun i => (b (ι i)).toLinearMap)
  (Matrix.detRowAlternating.compLinearMap φ).mkContinuous
    ((k.factorial : ℝ) * ∏ i : Fin k, ‖b (ι i)‖)
    (fun v => by
      change ‖Matrix.detRowAlternating (R := 𝕜) (n := Fin k)
            (show Matrix (Fin k) (Fin k) 𝕜 from fun r c => b (ι c) (v r))‖ ≤
          ((k.factorial : ℝ) * ∏ i : Fin k, ‖b (ι i)‖) * ∏ i : Fin k, ‖v i‖
      rw [show Matrix.detRowAlternating (R := 𝕜) (n := Fin k)
              (show Matrix (Fin k) (Fin k) 𝕜 from fun r c => b (ι c) (v r)) =
            Matrix.det (show Matrix (Fin k) (Fin k) 𝕜 from fun i j => b (ι i) (v j)) from by
          change Matrix.det (show Matrix (Fin k) (Fin k) 𝕜 from fun r c => b (ι c) (v r)) =
            Matrix.det (show Matrix (Fin k) (Fin k) 𝕜 from fun i j => b (ι i) (v j))
          rw [← Matrix.det_transpose]; rfl]
      rw [Matrix.det_apply]
      calc ‖∑ σ : Equiv.Perm (Fin k),
                Equiv.Perm.sign σ • ∏ i : Fin k, b (ι (σ i)) (v i)‖
          ≤ ∑ σ : Equiv.Perm (Fin k),
                ‖∏ i : Fin k, b (ι (σ i)) (v i)‖ := by
              refine (norm_sum_le _ _).trans (le_of_eq ?_)
              congr 1; ext σ; exact norm_units_zsmul _ _
        _ ≤ ∑ σ : Equiv.Perm (Fin k),
                ∏ i : Fin k, ‖b (ι (σ i))‖ * ‖v i‖ :=
              Finset.sum_le_sum fun σ _ => by
                have h1 : ‖∏ i : Fin k, b (ι (σ i)) (v i)‖ =
                    ∏ i : Fin k, ‖b (ι (σ i)) (v i)‖ := norm_prod _ _
                have h2 : ∏ i : Fin k, ‖b (ι (σ i)) (v i)‖ ≤
                    ∏ i : Fin k, ‖b (ι (σ i))‖ * ‖v i‖ :=
                  Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
                    (fun i _ => (b (ι (σ i))).le_opNorm _)
                exact h1.le.trans h2
        _ = ((k.factorial : ℝ) * ∏ i : Fin k, ‖b (ι i)‖) * ∏ i : Fin k, ‖v i‖ := by
              have hperm : ∀ σ : Equiv.Perm (Fin k),
                  ∏ i : Fin k, ‖b (ι (σ i))‖ * ‖v i‖ =
                  (∏ i : Fin k, ‖b (ι i)‖) * ∏ i : Fin k, ‖v i‖ := fun σ => by
                rw [Finset.prod_mul_distrib]
                congr 1
                rw [σ.prod_comp Finset.univ (fun i => ‖b (ι i)‖)
                  (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
              rw [Finset.sum_congr rfl (fun σ _ => hperm σ), Finset.sum_const,
                Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
              ring)

@[simp]
theorem elementaryCovector_apply
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (ι : Fin k → Fin n)
    (v : Fin k → E) :
    elementaryCovector b ι v =
      Matrix.det (show Matrix (Fin k) (Fin k) 𝕜 from fun i j => b (ι i) (v j)) := by
  change Matrix.det (show Matrix (Fin k) (Fin k) 𝕜 from fun r c => b (ι c) (v r)) =
    Matrix.det (show Matrix (Fin k) (Fin k) 𝕜 from fun i j => b (ι i) (v j))
  rw [← Matrix.det_transpose]; rfl

end ContinuousAlternatingMap
