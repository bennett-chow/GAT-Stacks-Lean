/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution
import RicciFlow.Analysis.Sobolev.CovectorJointRegularity
import RicciFlow.Analysis.Sobolev.CovectorEvaluation
import RicciFlow.Analysis.Sobolev.HodgeCovariantCore
import RicciFlow.Geometry.Manifold.CovectorFamily

/-! The all-order Sobolev Hodge equation gives the actual classical
one-form heat equation and joint spacetime regularity. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open RicciFlow.Analysis.Sobolev RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Hodge RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- All-order smooth Sobolev evolution satisfying the geometric Hodge
operator is a classical one-form heat solution, with the same sections. -/
theorem isOneFormHeatSolution_of_sobolev
    (g : ℝ → SmoothRiemannianMetric I M) (q : SmoothRiemannianMetric I M)
    {a b : ℝ} (F : ℝ → SmoothCcTensor q 0 1)
    (hs : ∀ n : ℕ, ContDiffOn ℝ ∞ (fun t => ccTensorToHs q 1 (n : ℝ) (F t)) (Icc a b))
    (hd : ∀ (n : ℕ) t, t ∈ Icc a b →
      HasDerivWithinAt (fun r => ccTensorToHs q 1 (n : ℝ) (F r))
        (hodgeOneFormHs q (g t) n (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F t))) (Icc a b) t) :
    IsOneFormHeatSolution g a b (fun r => compactTensorToCovariant q (F r)) := by
  let alpha := fun r => compactTensorToCovariant q (F r)
  constructor
  · have h := tensorFamily_contMDiffOn_of_cotangentToCLM
      (fun z : M × ℝ => alpha z.2 z.1)
      (contMDiffOn_covector_of_ccTensorToHs q (Icc a b) F hs)
    exact h.comp (contMDiffOn_snd.prodMk contMDiffOn_fst)
      (fun _ hz => ⟨hz.2, hz.1⟩)
  · intro r hr x v
    let k := Module.finrank ℝ E / 2 + 1
    let D := compactCovariantTensor q
      (roughLap0SField (g r) (alpha r) - ricciCovectorField (g r) (alpha r))
    have hD := hd k r ⟨hr.1.le, hr.2.le⟩
    rw [hodgeOneFormHs_ccTensorToHs] at hD
    have hp := hasDerivWithinAt_covector_apply_of_ccTensorToHs q k le_rfl F D hD x v
    have hi := hp.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    simpa only [D, compactCovariantTensor_apply_unit, ContMDiffSection.coe_sub,
      Pi.sub_apply, ricciCovectorField_apply, Tensor0SSpace.eval_eq, alpha,
      compactTensorToCovariant] using! hi

end RicciFlow.Analysis.Heat.Evolving
