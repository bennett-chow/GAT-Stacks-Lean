/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth convergence of bilinear forms from their basis coefficients -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff BigOperators
namespace RicciFlow.Analysis
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Finite ι]

/-- Smooth convergence of all entries in one fixed finite basis gives smooth
convergence of the actual continuous bilinear forms. -/
theorem mapCInf_bilinear_of_basis_entries (b : Module.Basis ι ℝ E)
    {U : Set V} (hU : IsOpen U)
    (g : ℕ → V → E →L[ℝ] E →L[ℝ] ℝ) (g₀ : V → E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U) (hg₀ : ContDiffOn ℝ ∞ g₀ U)
    (hconv : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n x => g n x (b i) (b j)) (fun x => g₀ x (b i) (b j))) :
    MapCInfConvergenceOnCompacts U g g₀ := by
  classical
  let _ := Fintype.ofFinite ι
  let B := E →L[ℝ] E →L[ℝ] ℝ
  let ev : B →ₗ[ℝ] (ι → ι → ℝ) :=
    { toFun := fun A i j => A (b i) (b j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective ev := by
    intro A A' heq
    have hlin : A.toLinearMap = A'.toLinearMap := by
      apply b.ext
      intro i
      have hinner : (A (b i)).toLinearMap = (A' (b i)).toLinearMap := by
        apply b.ext
        intro j
        exact congrFun (congrFun heq i) j
      exact DFunLike.ext _ _ (fun v => congrArg (fun f : E →ₗ[ℝ] ℝ => f v) hinner)
    exact DFunLike.ext _ _ (fun v => congrArg (fun f : E →ₗ[ℝ] E →L[ℝ] ℝ => f v) hlin)
  let T : (ι → ι → ℝ) →L[ℝ] B :=
    ev.leftInverse.toContinuousLinearMap
  have hT (A : B) : T (ev A) = A :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) A
  have hc i : MapCInfConvergenceOnCompacts U
      (fun n x j => g n x (b i) (b j)) (fun x j => g₀ x (b i) (b j)) :=
    mapCInfConvergence_pi hU (hconv i)
      (fun j n => ((hg n).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
      (fun j => (hg₀.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have he : MapCInfConvergenceOnCompacts U (fun n x => ev (g n x)) (fun x => ev (g₀ x)) :=
    mapCInfConvergence_pi hU hc
      (fun i n => contDiffOn_pi.mpr fun j =>
        ((hg n).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
      (fun i => contDiffOn_pi.mpr fun j =>
        (hg₀.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have h := mapCInfConvergence_clm hU T he
    (fun n => ev.toContinuousLinearMap.contDiff.comp_contDiffOn (hg n))
    (ev.toContinuousLinearMap.contDiff.comp_contDiffOn hg₀)
  simpa only [hT] using h

end RicciFlow.Analysis
