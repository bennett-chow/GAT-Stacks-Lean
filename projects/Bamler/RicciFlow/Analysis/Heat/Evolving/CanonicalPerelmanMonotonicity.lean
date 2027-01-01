/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanComparison
import RicciFlow.Analysis.Heat.Evolving.CompactAdjointPairing
import RicciFlow.Analysis.Heat.Evolving.CompactDataFiniteMass
import RicciFlow.Geometry.Metric.Distance.SmoothBallTruncation
import RicciFlow.Analysis.Integration.Integral.CutoffIntegrability
import RicciFlow.Analysis.Integration.Integral.VanishingErrorLimit
import RicciFlow.Analysis.Entropy.SlicePerelmanSmooth
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyC1
import RicciFlow.Analysis.Heat.Evolving.CanonicalMixedContinuity
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import RicciFlow.Analysis.Heat.Evolving.CanonicalBackwardWeight
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyGradient
import RicciFlow.Analysis.Heat.Evolving.CanonicalWeightedEntropySource
import RicciFlow.Analysis.Entropy.CompleteRicciPairing
import RicciFlow.Analysis.Entropy.BackwardPairings
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropySource
import RicciFlow.Analysis.Integration.MovingDominatedContinuity
import RicciFlow.Analysis.Heat.Evolving.CanonicalSquaredEntropy
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderTails
import RicciFlow.Analysis.Entropy.EntropyGradientControl
import RicciFlow.Analysis.Integration.Integral.UniformTwoMajorantTails
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteDensity
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderGaussian
import RicciFlow.Analysis.Heat.Evolving.TerminalFirstOrderControl
import RicciFlow.Analysis.Integration.MovingGaussianWindowTails
import RicciFlow.Analysis.Heat.Evolving.TerminalFirstOrderGaussian
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteEntropy
import RicciFlow.Analysis.Parabolic.Fisher.ConjugateEntropy
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingEntropy
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingIntegrability
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.RetainedGaussianEstimates
import RicciFlow.Analysis.Heat.Evolving.GeometricCoresFromRicciFlow
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Continuity of the complete Perelman pairing -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Parabolic
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B B₁ : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The actual complete canonical Perelman pairing is antitone on the full
positive open backward interval. Smooth compact terminal truncations, actual
complete comparison and signed adjoint duality discharge every boundary limit;
no cutoff Hessian or finite ambient volume hypothesis is assumed. -/
theorem canonical_complete_perelman_pairing_antitoneOn
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hDRm : ∀ t ∈ Icc a b, ∀ x : M,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 1 (g t) x ≤ B₁)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D)
    {s A : ℝ} (hs : s ∈ Ico a b) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A) :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    AntitoneOn (backwardPerelmanPairing g b u h) (Ioo 0 (b - s)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let u := terminalDensity K p b
  let v := fun τ => slicePerelmanV (g (b - τ)) (u τ) τ
  let h := fun τ => compactDataEvolution g K s f (b - τ)
  let μ := fun τ => riemannianVolumeMeasure I M (g (b - τ))
  have hvi (τ : ℝ) (hτ : τ ∈ Ioo 0 (b - s)) :
      Integrable (fun x => v τ x * h τ x) (μ τ) :=
    (canonical_complete_perelman_pairing_identity p g K hab hn hflow hcomplete hB
      hRm hDRm hKc hKd hs f hf hfc hfpos hA hfb hτ).1
  obtain ⟨hsm, hKpos, hmass, hcomp, _⟩ :=
    canonical_complete_heat_weight_laws p g K hab hn hflow hcomplete hB hRm hKc hKd
  have hmass' (r q : ℝ) (har : a ≤ r) (hrq : r < q) (hqb : q ≤ b) (x : M) :
      Integrable (fun y => K x q y r) (riemannianVolumeMeasure I M (g r)) ∧
      (∫ y, K x q y r ∂riemannianVolumeMeasure I M (g r)) ≤ 1 :=
    ⟨(hmass r q har hrq hqb x).1, (hmass r q har hrq hqb x).2.le⟩
  have hpos (τ : ℝ) (hτ : τ ∈ Ioo 0 (b - s)) (x : M) : 0 ≤ h τ x :=
    compactDataEvolution_nonneg (fun r hr => hKpos s r hs.1 hr.1 hr.2)
      hfpos (g := g) (b := b) (t := b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x
  dsimp only
  intro δ hδ T hT hδT
  by_cases hsame : δ = T
  · subst T
    exact le_rfl
  have hδT' : δ < T := lt_of_le_of_ne hδT hsame
  have hTfull : T < b - a := by linarith [hT.2, hs.1]
  have hδfull : δ ≤ b - a := hδT.trans hTfull.le
  obtain ⟨hu, hup, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u δ) :=
    hu.comp_contMDiff (f := fun x : M => (δ, x))
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨⟨hδ.1, hδfull⟩, mem_univ x⟩)
  have hvs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v δ) :=
    contMDiff_slicePerelmanV (g (b - δ)) hus (hup δ ⟨hδ.1, hδfull⟩) hδ.1
  obtain ⟨χ, hχs, hχc, hχrange, hχone, hχlim⟩ :=
    RicciFlow.Geometry.Metric.exists_smooth_complete_ball_truncations
      (g b) (hcomplete b ⟨hab.le, le_rfl⟩) p
  let F := fun j => ∫ x, χ j x * (v δ x * h δ x) ∂μ δ
  have hFlim : Tendsto F atTop (𝓝 (∫ x, v δ x * h δ x ∂μ δ)) :=
    RicciFlow.Analysis.Integration.Integral.integral_cutoff_tendsto (hvi δ hδ)
      (fun j => (hχs j).continuous.aestronglyMeasurable)
      (fun j => Eventually.of_forall (hχrange j)) (Eventually.of_forall hχlim)
  obtain ⟨C, hC, hlater, _⟩ :=
    canonical_complete_adjoint_laws p g K hab hn hflow hcomplete hB hRm hKc hKd
  have hiH : Integrable (h T) (μ T) :=
    compactDataEvolution_integrable_of_later_mass hKc
      (hKpos s (b - T) hs.1 (by linarith [hT.2]) (by linarith [hT.1]))
      (hlater s (b - T) hs.1 (by linarith [hT.2]) (by linarith [hT.1]))
      hs.1 (by linarith [hT.2]) (by linarith [hT.1]) hf.continuous hfc hfpos
  have htail := (canonical_complete_perelman_upper_bounded_and_decay p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ.1 hδfull).2
  let Q := (Module.finrank ℝ E : ℝ)^2 * B
  let D := Real.exp (Q * (T - δ)) * (∫ x, h T x ∂μ T)
  change (∫ x, v T x * h T x ∂μ T) ≤ ∫ x, v δ x * h δ x ∂μ δ
  apply RicciFlow.Analysis.Integration.Integral.le_limit_of_arbitrarily_small_eventual_errors
    (C := D) hFlim
  intro ε hε
  have happrox := RicciFlow.Analysis.Integration.eventually_le_cutoff_mul_add_of_upper_decay
    (v δ) (fun x => (riemannianEDistOf (g b) p x).toReal) χ hχrange hχone
    (fun η hη => by
      obtain ⟨R, hR, hr⟩ := htail η hη
      exact ⟨R, fun x hx => hr δ ⟨le_rfl, hδfull⟩ x hx⟩) hε
  filter_upwards [happrox] with j hj
  let φ := fun x => χ j x * v δ x
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ := (hχs j).mul hvs
  have hcφ : HasCompactSupport φ := (hχc j).mul_right
  have hcompare := canonical_complete_perelman_compact_comparison p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hδ.1 hδT' hTfull hφ hcφ hε.le hj T
      ⟨hδT, le_rfl⟩
  have hdual := complete_kernel_compact_adjoint_duality hsm hKpos hmass'
    (hcomp s (b - T) (b - δ) hs.1 (by linarith [hT.2])
      (by linarith) (by linarith [hδ.1])) hs.1 (by linarith [hT.2])
      (by linarith) (by linarith [hδ.1]) hf.continuous hfc hfpos hA hfb hφ.continuous hcφ
  let w := compactAdjointEvolution g K (b - δ) φ (b - T)
  have hwi : Integrable (fun x => w x * h T x) (μ T) := hdual.1
  have hei : Integrable (fun x => (ε * Real.exp (Q * (T - δ))) * h T x) (μ T) :=
    hiH.const_mul _
  calc
    _ ≤ ∫ x, w x * h T x + (ε * Real.exp (Q * (T - δ))) * h T x ∂μ T := by
      apply integral_mono (hvi T hT) (hwi.add hei)
      intro x
      have hh := mul_le_mul_of_nonneg_right (hcompare x) (hpos T hT x)
      change v T x * h T x ≤ w x * h T x +
        (ε * Real.exp (Q * (T - δ))) * h T x
      simpa only [v, u, w, Q, add_mul] using hh
    _ = F j + ε * D := by
      rw [integral_add hwi hei, integral_const_mul]
      have hwint : (∫ x, w x * h T x ∂μ T) = F j := by
        rw [hdual.2]
        apply integral_congr_ae
        filter_upwards with x
        dsimp only [φ]
        ring
      rw [hwint]
      dsimp only [D]
      ring

end RicciFlow.Analysis.Heat.Evolving
