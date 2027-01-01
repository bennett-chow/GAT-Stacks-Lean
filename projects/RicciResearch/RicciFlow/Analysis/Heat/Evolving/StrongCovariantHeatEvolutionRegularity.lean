/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatEvolutionClosedRegularity

/-! Finite-order time regularity of the constructed connection heat evolution in
operator norm. Each time derivative uses two extra spatial Sobolev derivatives. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
  (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
    (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
      (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))

/-- On the open slab, the actual connection heat evolution from H^m to H^n is C^k
whenever m is at least n+2k+1. The time and initial-data variables are thus
controlled in operator norm with the explicit parabolic derivative loss. -/
theorem strongCovariantHeatEvolutionHs_contDiffOn (q : SmoothRiemannianMetric I M)
    (k n m : ℕ) (hm : n + 2 * k + 1 ≤ m) :
    ContDiffOn ℝ k
      (fun a => (strongCovariantHeatEvolutionHs g rank V hb hg hV n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ m by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ)))) (Ioo 0 b) :=
  (strongCovariantHeatEvolutionHs_contDiffOn_Icc g rank V hb hg hV q k n m hm).mono
    Ioo_subset_Icc_self

end RicciFlow.Analysis.Heat
