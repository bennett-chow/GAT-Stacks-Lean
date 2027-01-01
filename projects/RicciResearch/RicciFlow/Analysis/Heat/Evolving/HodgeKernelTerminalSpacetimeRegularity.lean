/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeKernelTerminalSpacetimePairing
import RicciFlow.Geometry.Bundle.CovectorAlongMap

/-! Joint terminal-spacetime regularity of the actual bundle kernel,
including full local operator coordinates and all mixed derivatives. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s b : ℝ} (hsb : s < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s b))
  (hflow : ∀ r ∈ Icc s b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s b) r)

/-- The actual row is jointly smooth in terminal time and both endpoints
as a covector in the varying initial fiber. -/
theorem oneFormHeatEvolutionSmoothRow_joint_bundle_contMDiffOn_Ioc
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : (ℝ × M) × M => (⟨z.2,
        oneFormHeatEvolutionSmoothRow g hg hflow X z.1 z.2⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y)))
      ((Ioc s b ×ˢ univ) ×ˢ univ) := by
  intro z hz
  apply RicciFlow.Geometry.Bundle.contMDiffWithinAt_covectorAlongMap_of_apply
    (I := I) (J := (𝓘(ℝ, ℝ).prod I).prod I)
    (Prod.snd : (ℝ × M) × M → M) _ z hz contMDiffWithinAt_snd
  intro Y
  exact (oneFormHeatEvolutionSmoothRow_joint_contMDiffOn_Ioc g hg hflow X Y z hz)

/-- Interior restriction of the terminal-endpoint bundle regularity theorem. -/
theorem oneFormHeatEvolutionSmoothRow_joint_bundle_contMDiffOn
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : (ℝ × M) × M => (⟨z.2,
        oneFormHeatEvolutionSmoothRow g hg hflow X z.1 z.2⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y)))
      ((Ioo s b ×ˢ univ) ×ˢ univ) := by
  exact (oneFormHeatEvolutionSmoothRow_joint_bundle_contMDiffOn_Ioc g hg hflow X).mono
    (prod_mono (prod_mono Ioo_subset_Ioc_self Subset.rfl) Subset.rfl)

/-- Applying the actual kernel to a smooth initial one-form gives an actual
terminal covector jointly smooth in terminal time and both spatial endpoints. -/
theorem oneFormHeatEvolutionKernel_joint_bundle_apply_contMDiffOn_Ioc
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : (ℝ × M) × M => (⟨z.1.2,
        oneFormHeatEvolutionKernel g hg hflow z.1.1 z.1.2 z.2 (η z.2)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x)))
      ((Ioc s b ×ˢ univ) ×ˢ univ) := by
  intro z hz
  have hb : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I) I ∞
      (fun p : (ℝ × M) × M => p.1.2) := contMDiff_snd.comp contMDiff_fst
  apply RicciFlow.Geometry.Bundle.contMDiffWithinAt_covectorAlongMap_of_apply
    (I := I) (J := (𝓘(ℝ, ℝ).prod I).prod I)
    (fun p : (ℝ × M) × M => p.1.2) _ z hz hb.contMDiffAt.contMDiffWithinAt
  intro X
  exact (oneFormHeatEvolutionKernel_joint_pairing_contMDiffOn_Ioc g hg hflow X η z hz)

/-- Interior restriction of the terminal-endpoint bundle regularity theorem. -/
theorem oneFormHeatEvolutionKernel_joint_bundle_apply_contMDiffOn
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : (ℝ × M) × M => (⟨z.1.2,
        oneFormHeatEvolutionKernel g hg hflow z.1.1 z.1.2 z.2 (η z.2)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x)))
      ((Ioo s b ×ˢ univ) ×ˢ univ) := by
  exact (oneFormHeatEvolutionKernel_joint_bundle_apply_contMDiffOn_Ioc g hg hflow η).mono
    (prod_mono (prod_mono Ioo_subset_Ioc_self Subset.rfl) Subset.rfl)

/-- Full local operator-coordinate smoothness of the actual geometric kernel
in terminal time and both endpoints, with initial time fixed. -/
theorem oneFormHeatEvolutionKernel_coordinates_contMDiffWithinAt
    {r : ℝ} (hr : r ∈ Ioc s b) (x y : M) :
    ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod I)
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun z : (ℝ × M) × M => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        y z.2 x z.1.2
          (oneFormHeatEvolutionKernel g hg hflow z.1.1 z.1.2 z.2))
      ((Ioc s b ×ˢ univ) ×ˢ univ) ((r, x), y) := by
  have hz : ((r, x), y) ∈ (Ioc s b ×ˢ (univ : Set M)) ×ˢ (univ : Set M) :=
    ⟨⟨hr, mem_univ _⟩, mem_univ _⟩
  have hb : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I) I ∞
      (fun p : (ℝ × M) × M => p.1.2) := contMDiff_snd.comp contMDiff_fst
  apply RicciFlow.Geometry.Bundle.contMDiffWithinAt_kernelCoordinates_of_apply
    (I := I) (J := (𝓘(ℝ, ℝ).prod I).prod I)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun p : M => Tensor0SSpace 1 I p)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun p : M => Tensor0SSpace 1 I p)
    (Prod.snd : (ℝ × M) × M → M) (fun p : (ℝ × M) × M => p.1.2)
    _ ((r, x), y) hz contMDiffWithinAt_snd hb.contMDiffAt.contMDiffWithinAt
    (fun z => oneFormHeatEvolutionKernel g hg hflow z.1.1 z.1.2 z.2)
  intro η
  exact oneFormHeatEvolutionKernel_joint_bundle_apply_contMDiffOn_Ioc g hg hflow η
    ((r, x), y) hz

/-- Interior restriction gives ordinary smoothness in full operator coordinates. -/
theorem oneFormHeatEvolutionKernel_coordinates_contMDiffAt
    {r : ℝ} (hr : r ∈ Ioo s b) (x y : M) :
    ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod I)
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun z : (ℝ × M) × M => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        y z.2 x z.1.2
          (oneFormHeatEvolutionKernel g hg hflow z.1.1 z.1.2 z.2)) ((r, x), y) := by
  have hz : ((r, x), y) ∈ (Ioo s b ×ˢ (univ : Set M)) ×ˢ (univ : Set M) :=
    ⟨⟨hr, mem_univ _⟩, mem_univ _⟩
  exact ((oneFormHeatEvolutionKernel_coordinates_contMDiffWithinAt g hg hflow
    ⟨hr.1, hr.2.le⟩ x y).mono
      (prod_mono (prod_mono Ioo_subset_Ioc_self Subset.rfl) Subset.rfl)).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).prod isOpen_univ |>.mem_nhds hz)

end RicciFlow.Analysis.Heat.Evolving
