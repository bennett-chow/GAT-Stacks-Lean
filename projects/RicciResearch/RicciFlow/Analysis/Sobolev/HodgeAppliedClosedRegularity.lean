/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.HodgeMetricChange
import RicciFlow.Analysis.Sobolev.BundleCoefficientClosedRegularity
import RicciFlow.Geometry.Connection.CovariantDifferenceFamily
import RicciFlow.Geometry.Flow.RicciFlow.CoefficientRegularity

/-! Finite time regularity of actual geometric Hodge application on a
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

/-- The evolving metric trace of a fixed Hessian preserves finite time
regularity of a Sobolev curve on an closed time interval. -/
theorem covariantPrincipalPartHs_apply_contDiffOn_Icc
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (p n k : ℕ) (U : ℝ → TensorHs q 0 p ((n : ℝ) + 2))
    (hU : ContDiffOn ℝ k U (Icc a b)) :
    ContDiffOn ℝ k (fun t => covariantPrincipalPartHs q (g t) p n (U t)) (Icc a b) := by
  exact appHs_dyn_fin_Icc q (p + 2) p n k _ hab
    (RicciFlow.Geometry.Metric.cometricDoubleTraceFib_jointContMDiffOn g hg p) _
    ((iterCovGradHs q p 2 n).contDiff.comp_contDiffOn hU)

/-- The full connection correction preserves finite time regularity,
with the single spatial derivative loss encoded in its domain. -/
theorem covariantLowerOrderHs_apply_contDiffOn_Icc
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (p n k : ℕ) (U : ℝ → TensorHs q 0 p ((n : ℝ) + 1))
    (hU : ContDiffOn ℝ k U (Icc a b)) :
    ContDiffOn ℝ k (fun t => covariantLowerOrderHs q (g t) p n (U t)) (Icc a b) := by
  have hB (rank m : ℕ) (V : ℝ → TensorHs q 0 rank (m : ℝ))
      (hV : ContDiffOn ℝ k V (Icc a b)) :
      ContDiffOn ℝ k (fun t =>
        appHs q rank (rank + 1) m (covariantDifferenceCoefficient q (g t) rank) (V t)) (Icc a b) :=
    appHs_dyn_fin_Icc q rank (rank + 1) m k _ hab
      (covariantDifferenceFib_jointContMDiffOn q g (uniqueDiffOn_Icc hab) hg rank) V hV
  let D (a : ℕ) : TensorHs q 0 a ((n : ℝ) + 1) →L[ℝ]
      TensorHs q 0 (a + 1) (n : ℝ) :=
    (iterCovGradHs q a 1 n).comp
      (tensorHsInclusion (by norm_num : (n : ℝ) + ((1 : ℕ) : ℝ) ≤ (n : ℝ) + 1))
  let Jup := tensorHsInclusion (g := q) (r := 0) (s := p)
    (by norm_num : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1)
  let Jback := tensorHsInclusion (g := q) (r := 0) (s := p + 1)
    (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))
  let Jlow := tensorHsInclusion (g := q) (r := 0) (s := p)
    (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
  have hfirst := (D (p + 1)).contDiff.comp_contDiffOn
    (Jback.contDiff.comp_contDiffOn
      (hB p (n + 1) _ (Jup.contDiff.comp_contDiffOn hU)))
  have hsecond := hB (p + 1) n _ ((D p).contDiff.comp_contDiffOn hU)
  have hthird := hB (p + 1) n _ (hB p n _ (Jlow.contDiff.comp_contDiffOn hU))
  exact appHs_dyn_fin_Icc q (p + 2) p n k _ hab
    (RicciFlow.Geometry.Metric.cometricDoubleTraceFib_jointContMDiffOn g hg p) _
    ((hfirst.add hsecond).add hthird)

/-- Applying the actual geometric Hodge Laplacian preserves finite time
regularity, losing two spatial Sobolev derivatives. -/
theorem hodgeOneFormHs_apply_contDiffOn_Icc_of_flow
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (hflow : ∀ r ∈ Icc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc a b) r)
    (n k : ℕ) (U : ℝ → TensorHs q 0 1 ((n + 2 : ℕ) : ℝ))
    (hU : ContDiffOn ℝ k U (Icc a b)) :
    ContDiffOn ℝ k (fun t => hodgeOneFormHs q (g t) n (U t)) (Icc a b) := by
  let J2 := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
  let J1 := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by norm_num : (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ))
  let J0 := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  have hprincipal := covariantPrincipalPartHs_apply_contDiffOn_Icc q g hab hg 1 n k _
    (J2.contDiff.comp_contDiffOn hU)
  have hlower := covariantLowerOrderHs_apply_contDiffOn_Icc q g hab hg 1 n k _
    (J1.contDiff.comp_contDiffOn hU)
  have hricci := appHs_dyn_fin_Icc q 1 1 n k (fun t => ricciCovectorCoefficient q (g t)) hab
    (ricciCovectorFib_jointContMDiffOn_of_flow g (uniqueDiffOn_Icc hab) hg hflow) _
    (J0.contDiff.comp_contDiffOn hU)
  apply ((hprincipal.add hlower).sub hricci).congr
  intro t _
  rw [hodgeOneFormHs_eq_principal_add_lower]
  simp only [hodgeOneFormLowerOrderHs, _root_.sub_apply, ContinuousLinearMap.comp_apply]
  dsimp only [J2, J1, J0, Function.comp_def]
  rw [← tensorHsInclusion_trans_apply]
  abel

end RicciFlow.Analysis.Sobolev
