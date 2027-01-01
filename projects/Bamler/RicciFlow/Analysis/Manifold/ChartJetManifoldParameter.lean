/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetParameter
import RicciFlow.Geometry.Manifold.FiniteParameterDerivatives

/-!
# Actual finite chart observations with manifold parameters

A jointly finite-smooth family on its original open parameter domain has
continuous actual spatial observations. Parameters may include geometric poles;
no chart or smoothness assumption is imposed on a later compact restriction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ P] in
/-- A slice with fixed manifold parameter retains its original finite regularity. -/
theorem contMDiff_manifold_parameter_slice {T : Set P} {f : P → M → ℝ} {m : ℕ}
    (hf : ContMDiffOn (J.prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ))
    {p : P} (hp : p ∈ T) : ContMDiff I 𝓘(ℝ, ℝ) m (f p) := by
  rw [← contMDiffOn_univ]
  exact hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun _ _ => ⟨hp, mem_univ _⟩)

/-- Joint finite regularity on the original open manifold-parameter domain
proves continuity of the actual finite spatial observations, without extra derivatives. -/
theorem continuousOn_finiteChartJetFamily_of_manifold_contMDiff {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) {T : Set P} (hT : IsOpen T)
    (f : P → M → ℝ) (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hjoint : ContMDiffOn (J.prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ)) :
    ContinuousOn (finiteChartJetFamily K m T f hf) T := by
  apply continuousOn_finiteChartJetFamily K m T f hf
  intro i k hk
  let c := extChartAt I (K i).center
  have hchart : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, ℝ) m
      (fun w : E × P => f w.2 (c.symm w.1)) (c.target ×ˢ T) := by
    apply hjoint.comp
      (contMDiffOn_snd.prodMk ((contMDiffOn_extChartAt_symm (K i).center).comp
        contMDiffOn_fst (fun _ hw => hw.1)))
    exact fun _ hw => ⟨hw.2, mem_univ _⟩
  have hj := (hchart.iteratedFDeriv_fst_fin (isOpen_extChartAt_target (K i).center)
    hT k 0 (by omega)).continuousOn
  exact hj.comp ((continuous_subtype_val.comp_continuousOn continuousOn_snd).prodMk
    continuousOn_fst) (fun _ hw => ⟨(K i).subset_target (Subtype.property _), hw.1⟩)

end ChartedSpace
