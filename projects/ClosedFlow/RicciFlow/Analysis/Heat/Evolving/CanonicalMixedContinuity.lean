/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanIdentity
import RicciFlow.Geometry.Operator.Gradient.FamilyPairing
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

/-! # Continuity of the complete mixed potential-gradient pairing -/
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

/-- The actual complete mixed potential-gradient pairing is continuous on the
whole positive open backward interval, using the common first-order majorant. -/
theorem canonical_complete_mixed_pairing_continuousOn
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
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A)
 :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    let ψ := fun r => perelmanPotential (Module.finrank ℝ E) r (u r)
    ContinuousOn (fun r => ∫ x, u r x * (g (b - r)).inner x
      (gradientFun (g (b - r)) (ψ r) x) (gradientFun (g (b - r)) (h r) x)
      ∂riemannianVolumeMeasure I M (g (b - r))) (Ioo 0 (b - s)) := by
  dsimp only
  let u := terminalDensity K p b
  let h := fun r => compactDataEvolution g K s f (b - r)
  let ψ := fun r => perelmanPotential (Module.finrank ℝ E) r (u r)
  let F := fun r x => u r x * (g (b - r)).inner x
    (gradientFun (g (b - r)) (ψ r) x) (gradientFun (g (b - r)) (h r) x)
  obtain ⟨hu, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨hh, _, _, hhG, _⟩ := canonical_complete_backward_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  have hψ := contMDiffOn_perelmanPotential_of_time_parameter hu hp contDiffOn_id
    (fun _ hr => hr.1) (Module.finrank ℝ E)
  intro τ hτ
  let δ := τ / 2
  let T := (τ + (b - s)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [hτ.1]
  have hT : T ∈ Ioo (0 : ℝ) (b - s) := by
    dsimp only [T]
    constructor <;> linarith [hτ.1, hτ.2]
  have hτJ : τ ∈ Ioo δ T := by
    dsimp only [δ, T]
    constructor <;> linarith [hτ.1, hτ.2]
  have hJI : Ioo δ T ⊆ Ioo (0 : ℝ) (b - s) := fun r hr =>
    ⟨hδ.trans hr.1, hr.2.trans hT.2⟩
  have hJ : Ioo δ T ⊆ Icc δ (b - a) := fun r hr =>
    ⟨hr.1.le, by linarith [hr.2, hT.2, hs.1]⟩
  have hJO : Ioo δ T ⊆ Ioc (0 : ℝ) (b - a) := fun r hr => ⟨(hJI hr).1, (hJ hr).2⟩
  have hδT : δ ≤ b - a := (hJ hτJ).1.trans (hJ hτJ).2
  obtain ⟨W, _, hWi, hWbound, _⟩ := canonical_complete_first_order_majorant p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨G, hG, hgBound⟩ := hhG T hT
  have hgreg := (reversed_ricci_flow_locally_smooth g hflow).mono
    (hJO.trans Ioc_subset_Icc_self)
  have hFc : ContinuousOn (Function.uncurry F) (Ioo δ T ×ˢ univ) :=
    ((hu.mono (prod_mono hJO Subset.rfl)).mul
      (RicciFlow.Geometry.Operator.contMDiffOn_gradient_pairing_family
        (fun r => g (b - r)) hgreg (u := ψ) (h := h) (hψ.mono (prod_mono hJO Subset.rfl))
        (hh.mono (prod_mono (hJI.trans Ioo_subset_Ico_self) Subset.rfl)))).continuousOn
  have hb (r : ℝ) (hr : r ∈ Ioo δ T) (x : M) :
      |F r x| ≤ G * terminalFirstOrderControl g K p b r x := by
    have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := hu.comp_contMDiff
      (f := fun y : M => (r, y)) (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨hJO hr, mem_univ y⟩)
    dsimp only [F, ψ]
    rw [density_mul_potential_gradient_pairing (g (b - r)) hus (hp r (hJO hr)) (hJI hr).1 x,
      abs_neg]
    apply (RicciFlow.Analysis.Integration.ByParts.abs_gradient_pairing_le_of_gradient_sq_le
      (g (b - r)) hG (hgBound r ⟨(hJI hr).1.le, hr.2.le⟩) x).trans
    apply mul_le_mul_of_nonneg_left _ hG
    exact (le_abs_self _).trans
      (terminal_first_order_control_bounds g K p b r x (hp r (hJO hr) x)).2.2.2.2
  have hc := RicciFlow.Analysis.Integration.continuousOn_moving_integral_of_majorant
    (g b) (fun r => g (b - r))
    (fun α i j => (chartGramMatrix_joint_contMDiffOn (fun r => g (b - r)) (Ioo δ T)
      hgreg.contMDiffOn α i j).continuousOn) F hFc (hWi.const_mul G)
    (fun r hr x => by
      have hρ := (riemannianVolumeDensity_pos (g b) (g (b - r)) x).le
      have h₁ := mul_le_mul_of_nonneg_left (hb r hr x) hρ
      have h₂ := mul_le_mul_of_nonneg_left (hWbound r (hJ hr) x) hG
      change _ ≤ G * W x
      nlinarith only [h₁, h₂])
  exact ((hc τ hτJ).continuousAt (isOpen_Ioo.mem_nhds hτJ)).continuousWithinAt

end RicciFlow.Analysis.Heat.Evolving
