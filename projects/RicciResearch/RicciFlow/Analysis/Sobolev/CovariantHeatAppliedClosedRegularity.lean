/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantHeatOperator
import RicciFlow.Analysis.Sobolev.HodgeAppliedClosedRegularity
import RicciFlow.Analysis.Sobolev.BundleCoefficientClosedRegularity
import RicciFlow.Geometry.Connection.CovariantDifferenceFamily
import RicciFlow.Geometry.Flow.RicciFlow.CoefficientRegularity

/-! Finite time regularity of geometric connection heat application on a
closed time interval, with one-sided endpoint derivatives. -/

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

/-- Applying the geometric connection heat Laplacian preserves finite time
regularity, losing two spatial Sobolev derivatives. -/
theorem covariantHeatHs_apply_contDiffOn_Icc
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (rank : ℕ) (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank)
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc a b))
    (n k : ℕ) (U : ℝ → TensorHs q 0 rank ((n + 2 : ℕ) : ℝ))
    (hU : ContDiffOn ℝ k U (Icc a b)) :
    ContDiffOn ℝ k (fun t => covariantHeatHs q (g t) rank n (V t) (U t)) (Icc a b) := by
  let J2 := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
  let J1 := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by norm_num : (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ))
  let J0 := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  have hprincipal := covariantPrincipalPartHs_apply_contDiffOn_Icc q g hab hg rank n k _
    (J2.contDiff.comp_contDiffOn hU)
  have hlower := covariantLowerOrderHs_apply_contDiffOn_Icc q g hab hg rank n k _
    (J1.contDiff.comp_contDiffOn hU)
  have hpotential := appHs_dyn_fin_Icc q rank rank n k
    (fun t => ⟨V t, HasCompactSupport.of_compactSpace _⟩) hab hV _
    (J0.contDiff.comp_contDiffOn hU)
  apply ((hprincipal.add hlower).add hpotential).congr
  intro t _
  rw [covariantHeatHs_eq_principal_add_lower]
  simp only [covariantHeatLowerOrderHs, _root_.add_apply, ContinuousLinearMap.comp_apply]
  dsimp only [J2, J1, J0, Function.comp_def]
  rw [← tensorHsInclusion_trans_apply]
  abel

end RicciFlow.Analysis.Sobolev
