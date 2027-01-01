/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConservedMean
import RicciFlow.Analysis.Parabolic.WithinHeatResidual

/-! # The actual closed heat equation from joint smoothness

The closed-band residual is continuous and vanishes on the dense interior.
Thus a classical heat solution with the actual joint regularity satisfies
the endpoint-safe within equation at both original time faces.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Joint smoothness closes the actual heat equation at both endpoints;
no extension to either side of the physical interval is required. -/
theorem IsHeatSolution.hasDerivWithinAt_on_closed_slab
    {g : ℝ → SmoothRiemannianMetric I M} {s d : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (h : IsHeatSolution g s d φ u) (hsd : s < d)
    (hg : MetricFamilyLocallySmoothOn g s d)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc s d) (x : M) :
    HasDerivWithinAt (fun r => u r x) (sliceLaplacian g t (u t) x) (Icc s d) t := by
  let R := fun r => derivWithin (fun q => u q x) (Icc s d) r - sliceLaplacian g r (u r) x
  have hRc := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd)
    hg.contMDiffOn hu).continuousOn
  have hc : ContinuousOn R (Icc s d) := hRc.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, mem_univ x⟩)
  have hzero : EqOn R (fun _ => 0) (Ioo s d) := by
    intro r hr
    dsimp only [R]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2), (h.equation r hr x).deriv]
    exact sub_self _
  have heq : EqOn R (fun _ => 0) (Icc s d) := hzero.of_subset_closure hc continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo hsd.ne])
  have htm : ContDiffOn ℝ ∞ (fun r => u r x) (Icc s d) :=
    (hu.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun r hr => ⟨hr, mem_univ x⟩)).contDiffOn
  exact ((htm.differentiableOn (by simp) t ht).hasDerivWithinAt).congr_deriv
    (sub_eq_zero.mp (heq ht))
end RicciFlow.Analysis.Heat.Evolving
