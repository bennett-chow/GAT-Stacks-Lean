/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyEnvelope
import RicciFlow.Analysis.Parabolic.Fisher.EntropyBound
import RicciFlow.Analysis.Parabolic.Fisher.GaussianEnvelope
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
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff NNReal Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A Gaussian density bound and the actual conjugate equation give one
Gaussian envelope for density, absolute entropy, information and gradient norm
on every positive backward-time window. No lower Gaussian estimate is used. -/
theorem terminal_first_order_gaussian_envelopes
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (p : M)
    {a b B₀ B₁ P c δ : ℝ} (hn : 2 ≤ Module.finrank ℝ E)
    (hB₀ : 0 ≤ B₀) (hP : 0 < P) (hc : 0 < c) (hδ : 0 < δ) (hδT : δ ≤ b - a)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 0 (g t) x ≤ B₀)
    (hDRm : ∀ t ∈ Icc a b, ∀ x,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 1 (g t) x ≤ B₁)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (terminalDensity K p b)) (Ioc 0 (b - a) ×ˢ univ))
    (hpos : ∀ τ ∈ Ioc (0 : ℝ) (b - a), ∀ x, 0 < terminalDensity K p b τ x)
    (heq : ∀ τ ∈ Ioo (0 : ℝ) (b - a), ∀ x,
      HasDerivAt (fun r => terminalDensity K p b r x)
        (laplacian (metricCov (g (b - τ))) (g (b - τ)) (terminalDensity K p b τ) x -
          metricScalarAt (g (b - τ)) x * terminalDensity K p b τ x) τ)
    (d : M → ℝ)
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) (b - a), ∀ x,
      terminalDensity K p b τ x ≤ P * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(d x) ^ 2 / (c * τ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Icc δ (b - a), ∀ x,
      let u := terminalDensity K p b τ
      let Q := (g (b - τ)).inner x (gradientFun (g (b - τ)) u x)
        (gradientFun (g (b - τ)) u x)
      let G := τ ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(d x) ^ 2 / (2 * c * τ))
      u x ≤ C * G ∧ |terminalPotential (Module.finrank ℝ E) K p b τ x * u x| ≤ C * G ∧
        Q / u x ≤ C * G ∧ Real.sqrt Q ≤ C * G := by
  obtain ⟨F, hF, hFb⟩ := terminal_entropy_gaussian_envelope (Module.finrank ℝ E) K p b d
    hP.le hc (fun τ hτ x => (hpos τ hτ x).le) hbound
  let H := conjugateHamiltonConstant (Module.finrank ℝ E) B₀ B₁ (b - a)
  have hH : 0 ≤ H := (conjugateHamiltonConstant_pos (Module.finrank ℝ E) hB₀
    (hδ.le.trans hδT)).le
  let q := Real.log P + (Module.finrank ℝ E : ℝ) / 2 * Real.log (8 * Real.pi) + 1
  let E₀ := (2 * H / δ) * (F + |q| * P)
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  let G₀ := Real.sqrt (E₀ * P)
  have hG₀ : 0 ≤ G₀ := Real.sqrt_nonneg _
  let C := P + F + E₀ + G₀ + 1
  have hPC : P ≤ C := by dsimp [C]; linarith
  have hFC : F ≤ C := by dsimp [C]; linarith
  have hEC : E₀ ≤ C := by dsimp [C]; linarith
  have hGC : G₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, lt_of_lt_of_le hP hPC, ?_⟩
  intro τ hτ x
  have ht : τ ∈ Ioc (0 : ℝ) (b - a) := ⟨hδ.trans_le hτ.1, hτ.2⟩
  let u := terminalDensity K p b τ
  let Q := (g (b - τ)).inner x (gradientFun (g (b - τ)) u x)
    (gradientFun (g (b - τ)) u x)
  let W := τ ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(d x) ^ 2 / (2 * c * τ))
  have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
  have huP : u x ≤ P * W := by
    apply (hbound τ ht x).trans
    have hh := gaussian_exp_le_of_width_le (d := d x) ht.1 hc (show c ≤ 2 * c by linarith)
    simpa only [W, mul_assoc, mul_assoc (2 : ℝ)] using
      mul_le_mul_of_nonneg_left hh (mul_nonneg hP.le (Real.rpow_nonneg ht.1.le _))
  have hfP : |terminalPotential (Module.finrank ℝ E) K p b τ x * u x| ≤ F * W := by
    simpa only [W, u, mul_assoc] using hFb τ ht x
  have hamp (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (b - a)) (y : M) :
      terminalDensity K p b r y ≤ P * r ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    (hbound r hr y).trans (mul_le_of_le_one_right
      (mul_nonneg hP.le (Real.rpow_nonneg hr.1.le _))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (mul_pos hc hr.1).le)))
  have hhalf := half_time_conjugate_information_bound g le_rfl hn hB₀ hP hflow hcomplete
    hRm hDRm (terminalDensity K p b) hu hpos hamp heq ht x
  have hQ : 0 ≤ Q := metric_inner_self_nonneg (g (b - τ)) x _
  have hE : Q / u x ≤ E₀ * W :=
    information_envelope_of_half_time_bound hδ hτ.1 hH (hpos τ ht x).le
      (div_nonneg hQ (hpos τ ht x).le) huP hfP hhalf
  have hG : Real.sqrt Q ≤ G₀ * W :=
    sqrt_gradient_envelope_of_information (hpos τ ht x) hE₀ hP.le hW hE huP
  exact ⟨huP.trans (mul_le_mul_of_nonneg_right hPC hW),
    hfP.trans (mul_le_mul_of_nonneg_right hFC hW),
    hE.trans (mul_le_mul_of_nonneg_right hEC hW),
    hG.trans (mul_le_mul_of_nonneg_right hGC hW)⟩

end RicciFlow.Analysis.Heat.Evolving
