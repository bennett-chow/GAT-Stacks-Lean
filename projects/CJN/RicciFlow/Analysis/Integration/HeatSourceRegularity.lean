/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.CompactSmoothFamily
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Joint smoothness of the source determined by a smooth scalar heat equation. -/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff

namespace RicciFlow.Analysis
open DifferentialGeometry Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- An actual smooth solution determines a smooth source on the open time
domain. This is local regularity and has no global integrability assumptions. -/
theorem heatSource_joint_smooth (g : SmoothRiemannianMetric I M)
    {F S : ℝ → M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ univ))
    (hPDE : ∀ s ∈ J, ∀ y,
      HasDerivAt (fun r => F r y) (laplacian (LeviCivita g) g (F s) y + S s y) s) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => S p.1 p.2) (J ×ˢ univ) := by
  have hd := timeDeriv_joint_smooth hJ hF
  have hl := contMDiffOn_laplacian_leviCivita_prod_of_isOpen g (hJ.prod isOpen_univ) hF
  apply (hd.sub hl).congr
  intro p hp
  rw [(hPDE p.1 hp.1 p.2).deriv]
  ring

end RicciFlow.Analysis
