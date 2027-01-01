/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.HodgeFamily
import RicciFlow.Analysis.Sobolev.BundleCoefficientOperatorClosedRegularity
import RicciFlow.Analysis.Sobolev.HodgeMetricChange

/-! Smooth time dependence, in operator norm, of the actual Hodge
Laplacian on a fixed background Sobolev scale, through closed time endpoints. -/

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

/-- The evolving trace of the fixed Hessian is smooth in operator norm. -/
theorem covariantPrincipalPartHs_contDiffOn_Icc
    (g0 : SmoothRiemannianMetric I M) (p n : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun t => covariantPrincipalPartHs g0 (g t) p n) (Icc a b) := by
  exact (appHs_contDiffOn_Icc g0 (p + 2) p n _ hab
    (RicciFlow.Geometry.Metric.cometricDoubleTraceFib_jointContMDiffOn g hg p)).clm_comp
      contDiffOn_const

/-- The complete first-order connection correction is smooth in operator
norm from H^(n+1) to H^n on the closed time interval. -/
theorem covariantLowerOrderHs_contDiffOn_Icc
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (p n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => covariantLowerOrderHs g0 (g t) p n) (Icc a b) := by
  have hB (q m : ℕ) : ContDiffOn ℝ ∞
      (fun t => appHs g0 q (q + 1) m (covariantDifferenceCoefficient g0 (g t) q)) (Icc a b) :=
    appHs_contDiffOn_Icc g0 q (q + 1) m _ hab
      (covariantDifferenceFib_jointContMDiffOn g0 g (uniqueDiffOn_Icc hab) hg q)
  have hT : ContDiffOn ℝ ∞
      (fun t => appHs g0 (p + 2) p n (secondMetricCometricDoubleTraceField g0 (g t) p)) (Icc a b) :=
    appHs_contDiffOn_Icc g0 (p + 2) p n _ hab
      (RicciFlow.Geometry.Metric.cometricDoubleTraceFib_jointContMDiffOn g hg p)
  unfold covariantLowerOrderHs
  dsimp only
  fun_prop

/-- For a smooth Ricci flow, the full Hodge lower-order coefficient is
smooth in operator norm on the closed time interval. -/
theorem hodgeOneFormLowerOrderHs_contDiffOn_Icc_of_flow
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (hflow : ∀ r ∈ Icc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc a b) r) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => hodgeOneFormLowerOrderHs g0 (g t) n) (Icc a b) := by
  have hL := covariantLowerOrderHs_contDiffOn_Icc g0 g hab hg 1 n
  have hR : ContDiffOn ℝ ∞
      (fun t => appHs g0 1 1 n (ricciCovectorCoefficient g0 (g t))) (Icc a b) :=
    appHs_contDiffOn_Icc g0 1 1 n _ hab
      (ricciCovectorFib_jointContMDiffOn_of_flow g (uniqueDiffOn_Icc hab) hg hflow)
  exact hL.sub (hR.clm_comp contDiffOn_const)

/-- The full geometric Hodge operator is smooth in operator norm from H^(n+2) to H^n
on the closed time interval of the smooth Ricci flow. -/
theorem hodgeOneFormHs_contDiffOn_Icc_of_flow
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (hflow : ∀ r ∈ Icc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc a b) r) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => hodgeOneFormHs g0 (g t) n) (Icc a b) := by
  let J2 := tensorHsInclusion (g := g0) (r := 0) (s := 1)
    (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
  let J1 := tensorHsInclusion (g := g0) (r := 0) (s := 1)
    (by norm_num : (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ))
  have h2 := (covariantPrincipalPartHs_contDiffOn_Icc g0 1 n g hab hg).clm_comp
    (contDiffOn_const (c := J2))
  have h1 := (hodgeOneFormLowerOrderHs_contDiffOn_Icc_of_flow g0 g hab hg hflow n).clm_comp
    (contDiffOn_const (c := J1))
  apply (h2.add h1).congr
  intro t _
  apply ContinuousLinearMap.ext
  intro u
  exact hodgeOneFormHs_eq_principal_add_lower g0 (g t) n u

end RicciFlow.Analysis.Sobolev
