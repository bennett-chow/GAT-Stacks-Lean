/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LaplacianDefectGradientEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Manifold.BoundedCompactLocalExtension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1SmoothEnergy
import Mathlib.Tactic

/-! Original local smooth functions satisfy the Laplacian-defect gradient bound. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Integral.Measure Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual original function need only be smooth and bounded on B(8R).
A compact extension is constructed and then removed from BOTH source integrals;
the estimate retains the original Laplacian, gradient, balls and volume measure. -/
theorem integral_gradient_le_local_laplacian_defect_and_large_radius
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {r R q : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hq : 0 ≤ q)
    (hy : 8 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (36 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o (8 * R)))
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x ∈ riemannianBallOf g o (8 * R), |f x| ≤ A) :
    (∫ x in riemannianBallOf g o r, normGradSqFun g f x
      ∂riemannianVolumeMeasure I M g) ≤
      4 * A * (∫ x in riemannianBallOf g o (4 * R), |laplacian (LeviCivita g) g f x|
        ∂riemannianVolumeMeasure I M g) +
      8 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) * A ^ 2 *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hR : 0 < R := hr.trans_le hrR
  have hU : IsOpen (riemannianBallOf g o (8 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact (riemannianClosedBallOf g o (4 * R)) := hg.closedEBall_isCompact _ _
  have hKU : riemannianClosedBallOf g o (4 * R) ⊆ riemannianBallOf g o (8 * R) := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 8 * R by positivity)).mpr
      (by linarith))
  obtain ⟨F, hF, hFc, _, hFb, hFeq⟩ :=
    exists_bounded_compact_contMDiff_eq_near hK hU hKU hf hA hbound
  let F₀ : compactlySupportedSmoothFunctions I M := ⟨⟨F, hF⟩, hFc⟩
  have he := integral_gradient_le_laplacian_defect_and_large_radius
    g hg hn o y hr hrR hq hy hRic F₀ hA hFb
  have hsmall : riemannianBallOf g o r ⊆ riemannianClosedBallOf g o (4 * R) := by
    intro x hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hgrad : (∫ x in riemannianBallOf g o r, normGradSqFun g F₀.val x
      ∂riemannianVolumeMeasure I M g) =
      ∫ x in riemannianBallOf g o r, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
    intro x hx
    change normGradSqFun g F x = normGradSqFun g f x
    have hgerm : gradFun g F x = gradFun g f x := by
      rw [gradFun_def, gradFun_def, (hFeq x (hsmall hx)).mfderiv_eq]
      rfl
    simp only [normGradSqFun_def, hgerm]
  have hlap : (∫ x in riemannianBallOf g o (4 * R),
      |laplacian (LeviCivita g) g F₀.val x| ∂riemannianVolumeMeasure I M g) =
      ∫ x in riemannianBallOf g o (4 * R),
        |laplacian (LeviCivita g) g f x| ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
    intro x hx
    change |laplacian (LeviCivita g) g F x| = |laplacian (LeviCivita g) g f x|
    have hxK : x ∈ riemannianClosedBallOf g o (4 * R) :=
      (show riemannianEDistOf g o x < ENNReal.ofReal (4 * R) from hx).le
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hf.contMDiffAt (hU.mem_nhds (hKU hxK))) (hFeq x hxK)]
  rwa [hgrad, hlap] at he
end DifferentialGeometry
