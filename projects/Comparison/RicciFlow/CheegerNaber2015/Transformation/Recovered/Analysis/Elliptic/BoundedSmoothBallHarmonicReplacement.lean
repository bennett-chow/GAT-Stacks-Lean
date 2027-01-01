/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScalarH10HarmonicBound
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicReplacementLaplacianEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SmoothBallHarmonicReplacement
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1SmoothEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactScalarH1Energy
import DifferentialGeometry.Analysis.Calculus.Cutoff.Riemannian
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import Mathlib.Tactic

/-! Bounded harmonic replacement and actual geometric Laplacian-error energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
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

/-- Actual bounded compact smooth data admit a bounded smooth harmonic
replacement on the original Ricci-controlled ball. Its canonical and classical
gradient errors are controlled by the original L1 Laplacian defect. -/
theorem exists_bounded_smooth_ball_harmonic_replacement
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : compactlySupportedSmoothFunctions I M) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, |f.val x| ≤ A) :
    let u₀ : TensorH1Compl g 0 0 :=
      smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f⟩
    ∃ (u : TensorH1Compl g 0 0) (b : M → ℝ),
      u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R) ∧
      b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0) ∧
      (∀ x ∈ riemannianBallOf g o R, |b x| ≤ A) ∧
      (∀ v ∈ scalarH10 g (riemannianBallOf g o R),
        ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0) ∧
      ‖tensorCovGradL2Compl g 0 0 (u₀ - u)‖ ^ 2 ≤
        2 * A * ∫ x in riemannianBallOf g o R, |laplacian (LeviCivita g) g f.val x|
          ∂riemannianVolumeMeasure I M g ∧
      IntegrableOn (normGradSqFun g (fun x => f.val x - b x))
        (riemannianBallOf g o R) (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o R, normGradSqFun g (fun z => f.val z - b z) x
        ∂riemannianVolumeMeasure I M g) ≤
        2 * A * ∫ x in riemannianBallOf g o R, |laplacian (LeviCivita g) g f.val x|
          ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let u₀ : TensorH1Compl g 0 0 :=
    smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f⟩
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
  have hrep₀ : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[μ] (f.val : M → ℝ) := by
    dsimp only [u₀]
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f) 2)
  obtain ⟨L, _, hfLip⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (f.val.contMDiff.of_le (by simp)) f.property
  have hbu := scalarH10_ae_abs_le_of_harmonic_compact_datum_bound g hU hK hUK
    hC.le hA hcoercive hfLip f.property hbound u₀ u hrep₀ hu.1 hu.2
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
  have herror := tensorH1_harmonic_replacement_energy_le_laplacian
    g hU.measurableSet f hbound u hu.1 hu.2 hbu
  have hdiff : (tensorH1ScalarLpNoncompact g (u₀ - u) : M → ℝ)
      =ᵐ[μ] fun x => f.val x - b x := by
    rw [map_sub]
    filter_upwards [hrep₀, hrep, Lp.coeFn_sub
      (tensorH1ScalarLpNoncompact g u₀) (tensorH1ScalarLpNoncompact g u)] with x hx hy hxy
    rw [hxy]
    change tensorH1ScalarLpNoncompact g u₀ x - tensorH1ScalarLpNoncompact g u x = _
    rw [hx, ← hy]
  have henergy := tensorH1_local_smooth_gradient_energy_le g (u₀ - u) hU
    ((f.val.contMDiff.contMDiffOn.sub hb).of_le (by simp)) hdiff
  exact ⟨u, b, hu.1, hb, hrep, hbharm, hbabs, hu.2, herror, henergy.1,
    henergy.2.trans herror⟩
end DifferentialGeometry
