/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeEvaluationSpacetimeClosedRegularity

/-! Joint interior spacetime smoothness in operator norm of actual heat
evaluation on the original geometric L² space. Positive-time smoothing
removes the initial Sobolev restriction. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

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

include hsb in
/-- Directional evaluation of the actual Hodge evolution is jointly
smooth in the terminal time and point, in operator norm on initial L² data.
The conclusion includes dimension zero and every interior positive time. -/
theorem oneFormHeatEvolutionEvaluationL2_contMDiffOn
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, TensorL2 0 1 (g s) →L[ℝ] ℝ) ∞
      (oneFormHeatEvolutionEvaluationL2 g hg hflow X) (Ioo s b ×ˢ univ) :=
  (oneFormHeatEvolutionEvaluationL2_contMDiffOn_Ioc g hsb hg hflow X).mono
    (prod_mono Ioo_subset_Ioc_self Subset.rfl)

end RicciFlow.Analysis.Heat.Evolving
