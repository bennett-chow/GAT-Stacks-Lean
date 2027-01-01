/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Compact smooth convergence of finite vector combinations -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace RicciFlow.Analysis.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Convergent scalar coordinates give the actual finite vector combination,
with the same sequence and compact smooth convergence. -/
theorem mapCInfConvergence_sum_smul {U : Set E} (hU : IsOpen U)
    (v : ι → F) {f : ι → ℕ → E → ℝ} {f₀ : ι → E → ℝ}
    (h : ∀ i, MapCInfConvergenceOnCompacts U (f i) (f₀ i))
    (hf : ∀ i n, ContDiffOn ℝ ∞ (f i n) U)
    (hf₀ : ∀ i, ContDiffOn ℝ ∞ (f₀ i) U) :
    MapCInfConvergenceOnCompacts U
      (fun n x => ∑ i, f i n x • v i) (fun x => ∑ i, f₀ i x • v i) := by
  let L : (ι → ℝ) →ₗ[ℝ] F :=
    { toFun := fun z => ∑ i, z i • v i
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.smul_sum, smul_smul] }
  exact mapCInfConvergence_clm hU L.toContinuousLinearMap
    (mapCInfConvergence_pi hU h hf hf₀)
    (fun n => contDiffOn_pi.mpr (fun i => hf i n)) (contDiffOn_pi.mpr hf₀)

end RicciFlow.Analysis.Compactness
