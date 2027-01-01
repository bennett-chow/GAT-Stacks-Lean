/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.HodgeFamily
import RicciFlow.Analysis.Sobolev.HodgeMetricChange

/-! Operator-norm continuity of the complete geometric Hodge Laplacian,
including the supplied time endpoints. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Connection RicciFlow.Geometry.Hodge RicciFlow.Geometry.Flow
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The full geometric Hodge operator is continuous from H^(n+2) to H^n
on the given time set of a smooth Ricci flow. -/
theorem hodgeOneFormHs_continuousOn_of_flow
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r) (n : ℕ) :
    ContinuousOn (fun t => hodgeOneFormHs g0 (g t) n) S := by
  let J2 := tensorHsInclusion (g := g0) (r := 0) (s := 1)
    (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
  let J1 := tensorHsInclusion (g := g0) (r := 0) (s := 1)
    (by norm_num : (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ))
  have h2 := (covariantPrincipalPartHs_continuousOn_of_joint g0 1 n g hg).clm_comp
    (continuousOn_const (c := J2))
  have h1 := (hodgeOneFormLowerOrderHs_continuousOn_of_flow g0 g hS hg hflow n).clm_comp
    (continuousOn_const (c := J1))
  apply (h2.add h1).congr
  intro t _
  apply ContinuousLinearMap.ext
  intro u
  exact hodgeOneFormHs_eq_principal_add_lower g0 (g t) n u

end RicciFlow.Analysis.Sobolev
