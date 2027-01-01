/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ParabolicChart

/-! # Joint smoothness of the actual parabolic Euclidean chart representation -/
set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped ContDiff
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry.Analysis.Schauder
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint manifold smoothness gives joint Euclidean smoothness of the exact
parabolic chart representation on the true chart target and original time set. -/
theorem contDiffOn_parabolicEuclideanChartRepresentation
    (u : ℝ → M → ℝ) (J : Set ℝ) (p : M)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (parabolicEuclideanChartRepresentation I p u))
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  let Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let Ψ : ℝ × Ec → ℝ × M :=
    fun z => (z.1, (extChartAt I p).symm ((toEuclidean (E := E)).symm z.2))
  have he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Ec)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × Ec => (toEuclidean (E := E)).symm z.2) :=
    (toEuclidean (E := E)).symm.contDiff.contMDiff.comp contMDiff_snd
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Ec)) (𝓘(ℝ, ℝ).prod I) ∞ Ψ
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) :=
    contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm p).comp he.contMDiffOn
      (fun z hz => hz.2))
  have hh := hu.comp hΨ (fun z hz => ⟨hz.1, mem_univ _⟩)
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hh

end RicciFlow.Geometry.Operator
