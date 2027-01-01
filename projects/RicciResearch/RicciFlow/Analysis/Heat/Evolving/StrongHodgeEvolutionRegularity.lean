/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeEvolutionClosedRegularity

/-! Finite-order time regularity of the constructed Hodge evolution in
operator norm. Each time derivative uses two extra spatial Sobolev derivatives. -/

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

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)

/-- On the open slab, the actual Hodge evolution from H^m to H^n is C^k
whenever m is at least n+2k+1. The time and initial-data variables are thus
controlled in operator norm with the explicit parabolic derivative loss. -/
theorem strongHodgeEvolutionHs_contDiffOn (q : SmoothRiemannianMetric I M)
    (k n m : ℕ) (hm : n + 2 * k + 1 ≤ m) :
    ContDiffOn ℝ k
      (fun a => (strongHodgeEvolutionHs g hb hg hflow n q a).comp
        (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ m by omega) :
          ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ)))) (Ioo 0 b) :=
  (strongHodgeEvolutionHs_contDiffOn_Icc g hb hg hflow q k n m hm).mono
    Ioo_subset_Icc_self

end RicciFlow.Analysis.Heat
