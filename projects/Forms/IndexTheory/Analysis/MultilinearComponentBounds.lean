import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Tactic

/-! # Operator norm bounds from finite multilinear components -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]

private local instance (k : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ)) :=
  by exact ContinuousMultilinearMap.normedAddCommGroup' (𝕜 := ℝ) (G' := E) (G := E →L[ℝ] E →L[ℝ] ℝ) (ι := Fin k)

private local instance (k : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ)) :=
  by exact ContinuousMultilinearMap.normedSpace' (𝕜 := ℝ) (𝕜' := ℝ) (G' := E) (G := E →L[ℝ] E →L[ℝ] ℝ) (ι := Fin k)

/-- In a fixed finite basis, a simultaneous bound on all components of a
bilinear-valued multilinear map controls its operator norm. The constant
is independent of the map and the component bound. -/
theorem exists_norm_le_of_multilinear_bilinear_components
    (b : Module.Basis ι ℝ E) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ),
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ s : Fin k → ι, ∀ i j : ι, |T (fun d => b (s d)) (b i) (b j)| ≤ δ) →
      ‖T‖ ≤ C * δ := by
  classical
  let ev :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ]
        ((Fin k → ι) → ι → ι → ℝ) :=
    { toFun := fun T s i j => T (fun d => b (s d)) (b i) (b j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective ev := by
    intro T S h
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin k => b)
    intro s
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    exact congrFun (congrFun (congrFun h s) i) j
  let _ : FiniteDimensional ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ)) :=
    FiniteDimensional.of_injective ev hinj
  obtain ⟨C, hC, hb⟩ := ev.injective_iff_antilipschitz.mp hinj
  refine ⟨C, by exact_mod_cast hC, fun T δ hδ hcomp => ?_⟩
  have ht : ‖T‖ ≤ (C : ℝ) * ‖ev T‖ := ZeroHomClass.bound_of_antilipschitz ev hb T
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  exact (pi_norm_le_iff_of_nonneg hδ).mpr fun s =>
    (pi_norm_le_iff_of_nonneg hδ).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hδ).mpr fun j => hcomp s i j

end IndexTheory
