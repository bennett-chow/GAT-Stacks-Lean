/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CotangentExteriorPrefixLinearAction

/-! # Constant centered lower-triangular action on cotangent exterior prefixes

The fixed-basepoint centering in Bamler, arXiv:2009.03243v2,
`eq_omega_l_def` and the proof of `Cl_splitting_x_pp`, subtracts a constant
vector before applying the same lower-triangular action. Both cotangent
exterior norms use the same metric data.
-/

set_option autoImplicit false
noncomputable section
universe u v w
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

private theorem centered_row_function_eq {M : Type w} {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → M → ℝ)
    (c : Fin k → ℝ) (i : Fin k) :
    (fun q => ∑ j, A i j * (f j q - c j)) =
      (fun q => (∑ j, A i j * f j q) - ∑ j, A i j * c j) := by
  funext q
  simp only [mul_sub, Finset.sum_sub_distrib]

variable {E : Type u} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem differential1FormFun_sub_const {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (a : ℝ) :
    differential1FormFun (I := I) (fun q => f q - a) x =
      differential1FormFun (I := I) f x := by
  unfold differential1FormFun
  rw [show (fun q => f q - a) = f - (fun _ => a) from rfl]
  rw [_root_.mvfderiv_sub hf mdifferentiableAt_const, _root_.mvfderiv_const, sub_zero]

private theorem centered_row_differential {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → M → ℝ)
    (c : Fin k → ℝ) (x : M)
    (hf : ∀ j, MDifferentiableAt I 𝓘(ℝ) (f j) x) (i : Fin k) :
    differential1FormFun (I := I) (fun q => ∑ j, A i j * (f j q - c j)) x =
      differential1FormFun (I := I) (fun q => ∑ j, A i j * f j q) x := by
  classical
  rw [centered_row_function_eq A f c i]
  apply differential1FormFun_sub_const
  have hfun : (fun q => ∑ j, A i j * f j q) = ∑ j, A i j • f j := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact MDifferentiableAt.sum (t := Finset.univ) fun j _ => (hf j).const_smul (A i j)

/-- Subtracting any constant center before a constant lower-triangular row
 action preserves the absolute prefix diagonal scaling of the original
 cotangent exterior norm, including empty, singular and dependent prefixes. -/
theorem cotangent_exterior_prefix_norm_centered_row_action_of_isLowerTriangular :
    ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      (g : SmoothRiemannianMetric I M) {k ℓ : ℕ} (hℓ : ℓ ≤ k)
      (A : Matrix (Fin k) (Fin k) ℝ), A.IsLowerTriangular →
      ∀ (f : Fin k → M → ℝ) (c : Fin k → ℝ) (x : M),
      (∀ j, MDifferentiableAt I 𝓘(ℝ) (f j) x) →
      (let D := cotangentMetricData (I := I) g x
       letI : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
         D.toNormedAddCommGroupOfTopology
       letI : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
         D.toInnerProductSpaceOfTopology
       ‖exteriorPower.ιMulti ℝ ℓ
         (fun i => differential1FormFun (I := I)
           (fun q => ∑ j, A (Fin.castLE hℓ i) j * (f j q - c j)) x)‖ =
         |∏ i : Fin ℓ, A (Fin.castLE hℓ i) (Fin.castLE hℓ i)| *
           ‖exteriorPower.ιMulti ℝ ℓ
             (fun i => differential1FormFun (I := I) (f (Fin.castLE hℓ i)) x)‖)
 := by
  intro E H M _ _ _ _ I _ _ _ g k ℓ hℓ A hA f c x hf
  classical
  let D := cotangentMetricData (I := I) g x
  let : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
    D.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
    D.toInnerProductSpaceOfTopology
  calc
    _ = ‖exteriorPower.ιMulti ℝ ℓ
        (fun i => differential1FormFun (I := I)
          (fun q => ∑ j, A (Fin.castLE hℓ i) j * f j q) x)‖ := by
      apply congrArg (fun forms : Fin ℓ → Tensor0SSpace 1 I x =>
        ‖exteriorPower.ιMulti ℝ ℓ forms‖)
      funext i
      exact centered_row_differential A f c x hf (Fin.castLE hℓ i)
    _ = _ := cotangent_exterior_prefix_norm_row_action_of_isLowerTriangular
      I g hℓ A hA f x hf

end DifferentialGeometry.Geometry.Operator
