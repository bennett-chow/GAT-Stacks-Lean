/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormNormComparison
import RicciFlow.Analysis.Heat.Evolving.ExactOneFormSolution

/-! Domination and scalar differential intertwining for the constructed
one-form propagator, rather than for a supplied one-form heat solution. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- Scalar heat dominates the norm of the actual constructed one-form
propagator. The two equations use the same evolving metric. -/
theorem oneFormHeatMap_norm_le_kernelEvolution
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) (x : M) :
    Real.sqrt (normSq0S (g t) x 1 (oneFormHeatMap g hst hg hflow η x)) ≤
      kernelEvolution g K s (fun y => Real.sqrt (normSq0S (g s) y 1 (η y))) t x := by
  have h := (oneFormHeatEvolution_isSolution g hst hg hflow η).norm_le_kernelEvolution
    hK hst (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩))
    (fun r hr x v w => (hflow r ⟨hr.1.le, hr.2.le⟩ x v w).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)) x
  simpa only [oneFormHeatEvolution_initial, oneFormHeatMap_apply] using h

/-- The actual constructed one-form propagator intertwines exterior
differentiation with the scalar kernel evolution on every smooth function. -/
theorem oneFormHeatMap_differential
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    oneFormHeatMap g hst hg hflow (duSec f f.contMDiff) x =
      differential1FormFun (kernelEvolution g K s f t) x := by
  obtain ⟨beta, hb, hb0, hrepr⟩ :=
    exists_exact_oneForm_heat_solution hK le_rfl hst le_rfl f
  have he := oneFormHeatEvolution_unique g hst hg hflow (duSec f f.contMDiff) hb hb0
  rw [oneFormHeatMap_apply, ← he ⟨hst.le, le_rfl⟩]
  exact hrepr t ⟨hst.le, le_rfl⟩ x

end RicciFlow.Analysis.Heat.Evolving
