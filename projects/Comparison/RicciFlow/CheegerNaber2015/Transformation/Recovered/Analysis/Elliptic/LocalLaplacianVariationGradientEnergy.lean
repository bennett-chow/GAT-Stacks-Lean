/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LaplacianVariationGradientEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BoundedCompactLipschitzExtension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1SmoothEnergy
import Mathlib.Tactic

/-! Original local Lipschitz functions satisfy the Laplacian-variation gradient bound. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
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

/-- The original function need only be Lipschitz and bounded on B(8R), with an
actual signed-measure Laplacian on B(4R). A compact extension is constructed
and removed from the conclusion; the original local variation is retained. -/
theorem integral_gradient_le_local_laplacian_variation_and_large_radius
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {r R q : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hq : 0 ≤ q)
    (hy : 8 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (36 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x ∈ riemannianBallOf g o (8 * R),
      ∀ z ∈ riemannianBallOf g o (8 * R),
      edist (f x) (f z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x z)
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x ∈ riemannianBallOf g o (8 * R), |f x| ≤ A)
    (σ : SignedMeasure M) [IsFiniteMeasure σ.variation]
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ riemannianBallOf g o (4 * R) →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ) :
    (∫ x in riemannianBallOf g o r, normGradSqFun g f x
      ∂riemannianVolumeMeasure I M g) ≤
      4 * A * σ.variation.real (riemannianBallOf g o (4 * R)) +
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
  obtain ⟨F, C, hF, hFc, _, hFb, hFeq⟩ :=
    exists_bounded_compact_lipschitz_eq_near g hK hU hKU hf hA hbound
  have hFσ (φ : C^∞⟮I, M; ℝ⟯) (hφc : HasCompactSupport (φ : M → ℝ))
      (hφU : tsupport (φ : M → ℝ) ⊆ riemannianBallOf g o (4 * R)) :
      (∫ x, F x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ := by
    rw [← hσ φ hφc hφU]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change F x * ΔG g φ x = f x * ΔG g φ x
    by_cases hx : x ∈ riemannianBallOf g o (4 * R)
    · have hxK : x ∈ riemannianClosedBallOf g o (4 * R) :=
        (show riemannianEDistOf g o x < ENNReal.ofReal (4 * R) from hx).le
      rw [(hFeq x hxK).eq_of_nhds]
    · have hz : laplacian (LeviCivita g) g φ x = 0 := by
        rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g φ.contMDiff.contMDiffAt
          contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp
            (fun hh => hx (hφU hh))), laplacian_const]
      have hΔzero : ΔG g φ x = 0 := by
        change ΔG g ⟨φ, φ.contMDiff⟩ x = 0
        rw [← laplacian_levi_eq g φ.contMDiff x, hz]
      rw [hΔzero, mul_zero, mul_zero]
  have he := integral_gradient_le_laplacian_variation_and_large_radius
    g hg hn o y hr hrR hq hy hRic hF hFc hA hFb σ hFσ
  have hsmall : riemannianBallOf g o r ⊆ riemannianClosedBallOf g o (4 * R) := by
    intro x hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hgrad : (∫ x in riemannianBallOf g o r, normGradSqFun g F x
      ∂riemannianVolumeMeasure I M g) =
      ∫ x in riemannianBallOf g o r, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
    intro x hx
    have hgerm : gradFun g F x = gradFun g f x := by
      rw [gradFun_def, gradFun_def, (hFeq x (hsmall hx)).mfderiv_eq]
      rfl
    simp only [normGradSqFun_def, hgerm]
  rwa [hgrad] at he
end DifferentialGeometry
