/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScalarH10HarmonicBound
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicReplacementMeasureEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.LocalH10GradientEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SmoothBallHarmonicReplacement
import DifferentialGeometry.Analysis.Calculus.Cutoff.Riemannian
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import Mathlib.Tactic

/-! Bounded harmonic replacement of original Lipschitz data with measure Laplacian. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original bounded compact Lipschitz data with an actual signed-measure
Laplacian admit a bounded smooth harmonic replacement on the original ball.
Its canonical boundary class, orthogonality and measure-controlled energy error
are all produced; no smooth Laplacian density is required. -/
theorem exists_bounded_ball_harmonic_replacement_of_lipschitz_measure
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x z, edist (f x) (f z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x z)
    (hfc : HasCompactSupport f) {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x, |f x| ≤ A)
    (σ : SignedMeasure M) [IsFiniteMeasure σ.variation]
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ riemannianBallOf g o R →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ) :
    ∃ (u₀ u : TensorH1Compl g 0 0) (b : M → ℝ),
      (tensorH1ScalarLpNoncompact g u₀ : M → ℝ)
        =ᵐ[riemannianVolumeMeasure I M g] f ∧
      u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R) ∧
      b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0) ∧
      (∀ x ∈ riemannianBallOf g o R, |b x| ≤ A) ∧
      (∀ v ∈ scalarH10 g (riemannianBallOf g o R),
        ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0) ∧
      ‖tensorCovGradL2Compl g 0 0 (u₀ - u)‖ ^ 2 ≤
        2 * A * σ.variation.real (riemannianBallOf g o R) ∧
      IntegrableOn (fun x => g.inner x (gradFun g b x - gradFun g f x)
        (gradFun g b x - gradFun g f x)) (riemannianBallOf g o R)
          (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o R, g.inner x (gradFun g b x - gradFun g f x)
        (gradFun g b x - gradFun g f x) ∂riemannianVolumeMeasure I M g) ≤
          2 * A * σ.variation.real (riemannianBallOf g o R) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨u₀, hrep₀⟩ := exists_tensorH1_of_compact_lipschitz g hf hfc
  let U := riemannianBallOf g o R
  let μ := riemannianVolumeMeasure I M g
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact (riemannianClosedBallOf g o R) := hg.closedEBall_isCompact _ _
  have hUK : U ⊆ riemannianClosedBallOf g o R := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le
  obtain ⟨u, hu, _⟩ := exists_unique_ball_harmonic_replacement g hg hn o y hR hq hy hRic u₀
  obtain ⟨b, hb, hrep, hbharm⟩ := scalarH10_orthogonal_exists_smooth_harmonic g hU u hu.2
  obtain ⟨C, hC, hcoercive⟩ := exists_ball_scalarH10_coercivity g hg hn o y hR hq hy hRic
  have hbu := scalarH10_ae_abs_le_of_harmonic_compact_datum_bound g hU hK hUK
    hC.le hA hcoercive hf hfc hbound u₀ u hrep₀ hu.1 hu.2
  have hbabs : ∀ x ∈ U, |b x| ≤ A := by
    let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
    have hae : ∀ᵐ x ∂μ.restrict U, |b x| ≤ A := by
      apply (ae_restrict_iff' hU.measurableSet).mpr
      filter_upwards [hrep, hbu] with x hx hy
      intro hxU
      rw [hx]
      exact hy hxU
    have hmin : (fun x => min |b x| A) =ᵐ[μ.restrict U] fun x => |b x| :=
      hae.mono fun _ hx => min_eq_left hx
    have heq := μ.eqOn_open_of_ae_eq hmin hU
      (hb.continuousOn.abs.inf continuousOn_const) hb.continuousOn.abs
    intro x hx
    exact min_eq_left_iff.mp (heq hx)
  have herror := tensorH1_harmonic_replacement_energy_le_laplacian_variation
    g hU.measurableSet f u₀ u hrep₀ σ hσ hA
    (Eventually.of_forall fun x _ => hbound x) hu.1 hu.2 hbu
  have hactual := tensorH1_scalarH10_actual_gradient_difference_energy g hU hf hfc
    (fun _ _ => Filter.EventuallyEq.rfl) (hb.of_le (by simp)) u₀ u hrep₀ hrep.symm hu.1
  refine ⟨u₀, u, b, hrep₀, hu.1, hb, hrep, hbharm, hbabs, hu.2,
    herror, hactual.1, ?_⟩
  rw [hactual.2, ← neg_sub u₀ u, map_neg, norm_neg]
  exact herror
end DifferentialGeometry
