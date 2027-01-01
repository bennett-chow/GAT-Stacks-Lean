/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition
import RicciFlow.Analysis.Calculus.Compactness.SmoothConvergenceLocality
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth coordinate convergence in the original manifold model -/
set_option autoImplicit false
noncomputable section
open Set Filter IsManifold
open scoped Topology ContDiff Manifold
namespace RicciFlow.Geometry.Manifold
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Calculus.Compactness
variable {M E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' W H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Compact smooth convergence on a covering family of genuine coordinate
patches implies the same canonical convergence in every smooth chart. Smoothness
of the input sequence may begin after a different finite prefix on each patch. -/
theorem mapCInfConvergenceOnCompacts_in_smooth_coordinates
    (S : Set M) (chart : κ → OpenPartialHomeomorph M E) (V : κ → Set E)
    (hchart : ∀ i, ContMDiffOn I 𝓘(ℝ, E) ∞ (chart i) (chart i).source)
    (hV : ∀ i, IsOpen (V i))
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (chart i).source ∧ chart i x ∈ V i)
    (f : ℕ → M → F) (g : M → F)
    (hf : ∀ i, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun y => f n ((chart i).symm y)) (V i))
    (hg : ∀ i, ContDiffOn ℝ ∞ (fun y => g ((chart i).symm y)) (V i))
    (hconv : ∀ i, MapCInfConvergenceOnCompacts (V i)
      (fun n y => f n ((chart i).symm y)) (fun y => g ((chart i).symm y)))
    (c : OpenPartialHomeomorph M E')
    (hc : ContMDiffOn 𝓘(ℝ, E') I ∞ c.symm c.target) :
    MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' S)
      (fun n y => f n (c.symm y)) (fun y => g (c.symm y)) := by
  let D (i : κ) : Set E' := c.target ∩ c.symm ⁻¹' ((chart i).source ∩ chart i ⁻¹' V i)
  have hD (i : κ) : IsOpen (D i) :=
    c.symm.continuousOn.isOpen_inter_preimage c.open_target
      ((chart i).continuousOn.isOpen_inter_preimage (chart i).open_source (hV i))
  apply mapCInfConvergenceOnCompacts_of_open_cover _ D hD
  · intro y hy
    obtain ⟨i, hi, hVi⟩ := hcover (c.symm y) hy.2
    exact mem_iUnion.mpr ⟨i, hy.1, hi, hVi⟩
  · intro i
    have hσ : ContDiffOn ℝ ∞ (fun y => chart i (c.symm y)) (D i) :=
      ((hchart i).comp
        (hc.mono (fun _ hy => hy.1))
        (fun _ hy => hy.2.1)).contDiffOn
    have hcomp := mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth
      (hD i) (hV i) (fun n y => f n ((chart i).symm y))
      (fun y => g ((chart i).symm y)) (fun y => chart i (c.symm y))
      (hconv i) (hf i) (hg i) hσ (fun _ hy => hy.2.2)
    apply hcomp.congr (hD i)
    · intro n y hy
      exact congrArg (f n) ((chart i).left_inv hy.2.1).symm
    · intro y hy
      exact congrArg g ((chart i).left_inv hy.2.1).symm

end RicciFlow.Geometry.Manifold
