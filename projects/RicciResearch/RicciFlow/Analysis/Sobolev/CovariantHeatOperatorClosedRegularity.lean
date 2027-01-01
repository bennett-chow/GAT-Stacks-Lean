/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantHeatFamily
import RicciFlow.Analysis.Sobolev.HodgeOperatorClosedRegularity

/-! Operator-norm smoothness for a smooth moving metric and an independent
smooth bundle potential, including the relative endpoint derivatives. -/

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
  {a b : ℝ} (hab : a < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
  (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel s s ℝ E)) ∞
    (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel s s ℝ E)
      (fun x => TensorRSSpace s s I x))) (univ ×ˢ Icc a b))

include hab hg hV in
/-- The lower-order connection and potential terms are operator-norm
smooth on the supplied closed time interval. -/
theorem covariantHeatLowerOrderHs_contDiffOn_Icc (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => covariantHeatLowerOrderHs q (g t) s n (V t)) (Icc a b) := by
  have hL := covariantLowerOrderHs_contDiffOn_Icc q g hab hg s n
  have hP := appHs_contDiffOn_Icc q s s n
    (fun t => ⟨V t, HasCompactSupport.of_compactSpace _⟩) hab hV
  exact hL.add (hP.clm_comp contDiffOn_const)

include hab hg hV in
/-- The complete connection heat operator is operator-norm smooth
from H^(n+2) to H^n for an arbitrary smooth metric and smooth potential. -/
theorem covariantHeatHs_contDiffOn_Icc (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => covariantHeatHs q (g t) s n (V t)) (Icc a b) := by
  let J2 := tensorHsInclusion (g := q) (r := 0) (s := s)
    (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
  let J1 := tensorHsInclusion (g := q) (r := 0) (s := s)
    (by norm_num : (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ))
  have h2 := (covariantPrincipalPartHs_contDiffOn_Icc q s n g hab hg).clm_comp
    (contDiffOn_const (c := J2))
  have h1 := (covariantHeatLowerOrderHs_contDiffOn_Icc q g s V hab hg hV n).clm_comp
    (contDiffOn_const (c := J1))
  apply (h2.add h1).congr
  intro t _
  apply ContinuousLinearMap.ext
  intro u
  exact covariantHeatHs_eq_principal_add_lower q (g t) s n (V t) u

end RicciFlow.Analysis.Sobolev
