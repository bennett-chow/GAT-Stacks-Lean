/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundPotentialJet
import RicciFlow.VolumeDichotomy.SignedRadialDerivativeBounds

/-! # The genuine first Ricci derivative is controlled by the first curvature jet -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
/-- A coarse dimensional trace estimate for the actual first Ricci jet. -/
theorem metric_ricci_first_jet_norm_le (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricRicci g) x)) ≤
      32 * curvDerivNorm 1 g x := by
  have hRic : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) := by
    simpa only [metricRicci,metricRm04,metricCov] using
      levi_civita_ricci_section_eq_riemann_trace g
  have hnorm := iterRic_normSq_le g (metricRm04 g) 1 x
  rw [← hRic,hdim] at hnorm
  have hs := Real.sqrt_le_sqrt hnorm
  change Real.sqrt (normSq0S g x 3 (iterCov g 2 (metricRicci g) 1 x)) ≤
    Real.sqrt ((4:ℝ)^5 * normSq0S g x 5 (iterCov g 4 (metricRm04 g) 1 x)) at hs
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (4:ℝ)^5)] at hs
  norm_num only [show Real.sqrt ((4:ℝ)^5) = 32 by norm_num, Nat.reduceAdd] at hs
  have hjet : Real.sqrt (normSq0S g x 5 (iterCov g 4 (metricRm04 g) 1 x)) =
      curvDerivNorm 1 g x := by
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
  rw [hjet] at hs
  change Real.sqrt (normSq0S g x 3 (iterCov g 2 (metricRicci g) 1 x)) ≤ _
  norm_num at hs
  exact hs

/-- The second potential covector jet is bounded by actual curvature, using
the soliton equation rather than an independent higher-potential hypothesis. -/
theorem soliton_gradient_covector_second_norm_le
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (hsol : gradientRicciSoliton g f 1) (x : M) :
    let G : SmoothTangentField (I := I) (M := M) :=
      ⟨gradFun g f,gradFun_contMDiff_total g f.contMDiff⟩
    Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricNabla0S g
      (partialEval0SField (metricTensorField g) G)) x)) ≤ 32*curvDerivNorm 1 g x := by
  intro G
  rw [soliton_gradient_covector_second_jet g f hsol]
  simp only [ContMDiffSection.coe_neg,Pi.neg_apply]
  rw [normSq0S_neg]
  exact metric_ricci_first_jet_norm_le g hdim x

end RicciFlow.VolumeDichotomy
