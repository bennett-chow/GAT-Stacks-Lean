/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.CompleteRoughGaussianProducer
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingEntropy
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingIntegrability
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.RetainedGaussianEstimates
import RicciFlow.Analysis.Heat.Evolving.GeometricCoresFromRicciFlow
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Complete entropy for the kernel determined by actual heat evolution -/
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
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The canonical complete kernel has the weighted terminal entropy limit.
The kernel is characterized only by bounded compact-data heat evolution; no
Gaussian bound, local asymptotic, entropy, or integrability conclusion is an input. -/
theorem canonical_complete_terminal_weighted_entropy
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D)
    (w : ℝ → M → ℝ) (w₀ : ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (b - a), Measurable (w τ))
    (hb : ∃ B ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) (b - a), ∀ y, |w τ y| ≤ B)
    (hl : Tendsto (Function.uncurry w)
      (𝓝[Ioc (0 : ℝ) (b - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀)) :
    (∀ τ ∈ Ioc (0 : ℝ) (b - a),
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p b τ y *
        terminalDensity K p b τ y * w τ y) (riemannianVolumeMeasure I M (g (b - τ)))) ∧
    Tendsto (fun τ => ∫ y, terminalPotential (Module.finrank ℝ E) K p b τ y *
      terminalDensity K p b τ y * w τ y ∂riemannianVolumeMeasure I M (g (b - τ)))
      (𝓝[Ioc (0 : ℝ) (b - a)] 0) (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * w₀)) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L, A, hmono, hcores, hcover, hgeometry, ι, hι, boxes, φ, K',
    hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater, hsm, hKs, heq, hlu,
    hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier,
    hconserved, hcomposition, hpositive, hcanonical, hrestriction, hleading, hdiag,
    hgauss⟩ := exists_canonical_complete_kernel_with_rough_gaussian p g hab hn
      hflow hcomplete hB hRm
  have hsame := hcanonical K hKc hKd
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have htime (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (b - a)) :
      a ≤ b - τ ∧ b - τ < b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have heqK (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (b - a)) (y : M) :
      K' p b y (b - τ) = K p b y (b - τ) :=
    hsame (x := ((b, p), (b - τ, y))) ⟨(htime τ hτ).1, (htime τ hτ).2, le_rfl⟩
  let Λ := Real.exp ((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a))
  obtain ⟨hRic, hupper⟩ := complete_entropy_terminal_geometry g hab (by omega)
    hflow (hcomplete b hbb) hB hRm
  have hu (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (b - a)) :
      Continuous (terminalDensity K' p b τ) := by
    have hcont := (hKs.contMDiffOn_fixed_pole le_rfl p).continuousOn
    have hmap : Continuous (fun y : M => (b - τ, y)) := continuous_const.prodMk continuous_id
    exact continuousOn_univ.mp (hcont.comp hmap.continuousOn
      (fun y _ => ⟨htime τ hτ, mem_univ y⟩))
  have hnonneg (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (b - a)) (y : M) :
      0 ≤ terminalDensity K' p b τ y :=
    hpos ((b, p), (b - τ, y)) ⟨(htime τ hτ).1, (htime τ hτ).2, le_rfl⟩
  have hbound := hgauss.2.2.1
  have hP := (hgauss.2.2.2 p).1
  have hgb (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (b - a)) (y : M) :=
    (hbound (b - τ) b (htime τ hτ).1 (htime τ hτ).2 le_rfl p y).2.2.2
  simp only [sub_sub_cancel] at hgb
  obtain ⟨B₀, hB₀, hbw⟩ := hb
  have hbe : ∃ D ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (b - a)] 0, ∀ y, |w τ y| ≤ D := by
    refine ⟨B₀, hB₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hbw τ hτ
  obtain ⟨_, ht⟩ := complete_moving_volume_weighted_entropy_limit g K' p hab.le
    hflow.metric_local_extension (hcomplete b hbb) (Real.exp_pos _) hupper
    (Real.sqrt_nonneg B) hP.le (show 0 < 16 * Λ by dsimp [Λ]; positivity)
    hRic hu hnonneg hgb (hleading b ⟨hab, le_rfl⟩ p) w w₀ hw hbe hl
  have hi := complete_moving_weighted_entropy_integrable g K' p
    (hcomplete b hbb) (Real.exp_pos _) hupper
    (Real.sqrt_nonneg B) hP.le (show 0 < 16 * Λ by dsimp [Λ]; positivity)
    hRic hu hnonneg hgb w hw (fun τ hτ => ⟨B₀, hB₀, hbw τ hτ⟩)
  have he (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (b - a)) :
      (fun y => terminalPotential (Module.finrank ℝ E) K' p b τ y *
        terminalDensity K' p b τ y * w τ y) =
      (fun y => terminalPotential (Module.finrank ℝ E) K p b τ y *
        terminalDensity K p b τ y * w τ y) := by
    funext y
    simp only [terminalPotential, Entropy.perelmanPotential, terminalDensity, heqK τ hτ y]
  refine ⟨?_, ?_⟩
  · intro τ hτ
    have hit := hi τ hτ
    rwa [he τ hτ] at hit
  · apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [he τ hτ]

end RicciFlow.Analysis.Heat.Evolving
