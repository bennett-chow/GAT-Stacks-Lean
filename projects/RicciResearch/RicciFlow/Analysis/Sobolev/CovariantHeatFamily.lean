/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantHeatOperator
import RicciFlow.Analysis.Sobolev.HodgeFamily

/-! Operator-norm continuity for a smooth moving metric and an independent
smooth bundle potential, without a Ricci-flow assumption. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
  (s : ℕ) (V : ℝ → TensorRSField (I := I) (M := M) ∞ s s)
  {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
  (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel s s ℝ E)) ∞
    (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel s s ℝ E)
      (fun x => TensorRSSpace s s I x))) (univ ×ˢ S))

include hS hg hV in
/-- The lower-order connection and potential terms are operator-norm
continuous on the entire supplied time set, including relative endpoints. -/
theorem covariantHeatLowerOrderHs_continuousOn (n : ℕ) :
    ContinuousOn (fun t => covariantHeatLowerOrderHs q (g t) s n (V t)) S := by
  have hL := covariantLowerOrderHs_continuousOn_of_joint q g hS hg s n
  have hP := appHs_continuousOn_of_joint q s s n
    (fun t => ⟨V t, HasCompactSupport.of_compactSpace _⟩) hV
  exact hL.add (hP.clm_comp continuousOn_const)

include hS hg hV in
/-- The complete connection heat operator is operator-norm continuous
from H^(n+2) to H^n for an arbitrary smooth metric and smooth potential. -/
theorem covariantHeatHs_continuousOn (n : ℕ) :
    ContinuousOn (fun t => covariantHeatHs q (g t) s n (V t)) S := by
  let J2 := tensorHsInclusion (g := q) (r := 0) (s := s)
    (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
  let J1 := tensorHsInclusion (g := q) (r := 0) (s := s)
    (by norm_num : (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ))
  have h2 := (covariantPrincipalPartHs_continuousOn_of_joint q s n g hg).clm_comp
    (continuousOn_const (c := J2))
  have h1 := (covariantHeatLowerOrderHs_continuousOn q g s V hS hg hV n).clm_comp
    (continuousOn_const (c := J1))
  apply (h2.add h1).congr
  intro t _
  apply ContinuousLinearMap.ext
  intro u
  exact covariantHeatHs_eq_principal_add_lower q (g t) s n (V t) u

end RicciFlow.Analysis.Sobolev
