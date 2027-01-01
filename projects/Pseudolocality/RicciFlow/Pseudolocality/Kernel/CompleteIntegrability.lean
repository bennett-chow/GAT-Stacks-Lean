/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalGeometricSmoothBoundary
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderMajorant
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderTails
import RicciFlow.Analysis.Heat.Evolving.CanonicalLaplacianIntegrability
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanIntegrability

/-! # Complete original integrability and literal boundary-tail contract -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Cutoff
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
  {a b B B₁ : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The original complete-kernel tail contract: common Gaussian and fixed-volume
majorants, all first-order integrability and tails, absolute Laplacian and Perelman
integrability and tails, and one geometrically constructed smooth cutoff sequence
for all four literal boundary errors. Integrability includes the oldest face and
is independent of the heat-weight start. No exhaustion premise is assumed. -/
theorem canonical_complete_integrability_and_boundary_tails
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
    {δ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ b - a) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ τ ∈ Icc δ (b - a), ∀ x,
      let u := terminalDensity K p b τ
      let Q := (g (b - τ)).inner x (gradientFun (g (b - τ)) u x)
        (gradientFun (g (b - τ)) u x)
      let G := τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g b) p x).toReal ^ 2 / (c * τ))
      u x ≤ C * G ∧ |terminalPotential (Module.finrank ℝ E) K p b τ x * u x| ≤ C * G ∧
        Q / u x ≤ C * G ∧ Real.sqrt Q ≤ C * G) ∧
    (∃ W : M → ℝ, (∀ x, 0 ≤ W x) ∧ Integrable W (riemannianVolumeMeasure I M (g b)) ∧
      (∀ τ ∈ Icc δ (b - a), ∀ x,
        riemannianVolumeDensity (g b) (g (b - τ)) x *
          terminalFirstOrderControl g K p b τ x ≤ W x) ∧
      (∀ τ ∈ Icc δ (b - a),
        Integrable (terminalFirstOrderControl g K p b τ)
          (riemannianVolumeMeasure I M (g (b - τ))) ∧
        (∫ x, terminalFirstOrderControl g K p b τ x
          ∂riemannianVolumeMeasure I M (g (b - τ))) ≤
          ∫ x, W x ∂riemannianVolumeMeasure I M (g b))) ∧
    ((∀ τ ∈ Icc δ (b - a), Integrable (terminalFirstOrderControl g K p b τ)
      (riemannianVolumeMeasure I M (g (b - τ)))) ∧
    (∀ τ ∈ Icc δ (b - a),
      let u := terminalDensity K p b τ
      let Q := fun x => (g (b - τ)).inner x (gradientFun (g (b - τ)) u x)
        (gradientFun (g (b - τ)) u x)
      let μ := riemannianVolumeMeasure I M (g (b - τ))
      Integrable u μ ∧
        Integrable (fun x => terminalPotential (Module.finrank ℝ E) K p b τ x * u x) μ ∧
        Integrable (fun x => Q x / u x) μ ∧ Integrable (fun x => Real.sqrt (Q x)) μ) ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ (b - a),
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ, terminalFirstOrderControl g K p b τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε) ∧
    (∃ C > (0 : ℝ), ∀ τ ∈ Icc δ (b - a),
      let Δu := laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (terminalDensity K p b τ)
      let μ := riemannianVolumeMeasure I M (g (b - τ))
      Integrable Δu μ ∧ (∫ x, Δu x ∂μ) = 0 ∧ (∫ x, |Δu x| ∂μ) ≤ C) ∧
    (∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ (b - a),
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ,
        |laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (terminalDensity K p b τ) x|
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε) ∧
    ((∃ C > (0 : ℝ), ∀ τ ∈ Icc δ (b - a),
      let v := slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ
      let μ := riemannianVolumeMeasure I M (g (b - τ))
      Integrable v μ ∧ (∫ x, |v x| ∂μ) ≤ C) ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ (b - a),
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ,
        |slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ x|
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε) ∧
    (∀ {s F η : ℝ}, s ∈ Ico a b → ∀ (f : M → ℝ),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → 0 ≤ F → (∀ x, f x ≤ F) →
      0 < η → δ ≤ b - s - η →
      ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, 1 ≤ ρ x) ∧
    let χ := fun n : ℕ => fun x : M => smoothRelativeProfile (ρ x / (n + 1 : ℝ))
    let q := fun τ => g (b - τ)
    let μ := fun τ => riemannianVolumeMeasure I M (q τ)
    let u := terminalDensity K p b
    let e := fun τ x => terminalPotential (Module.finrank ℝ E) K p b τ x * u τ x
    let v := fun τ => slicePerelmanV (q τ) (u τ) τ
    let h := fun τ => compactDataEvolution g K s f (b - τ)
    let J := Icc δ (b - s - η)
    let err := fun n τ x => h τ x * laplacian (LeviCivita (q τ)) (q τ) (χ n) x +
      2 * (q τ).inner x (gradientFun (q τ) (χ n) x) (gradientFun (q τ) (h τ) x)
    (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      ∀ x, χ n x ∈ Icc (0 : ℝ) 1) ∧
    (∀ Q : Set M, IsCompact Q → ∀ᶠ n in atTop, EqOn (χ n) (fun _ => 1) Q) ∧
    TendstoUniformlyOn (fun n τ => ∫ x, e τ x * err n τ x ∂μ τ)
      (fun _ => 0) atTop J ∧
    TendstoUniformlyOn (fun n τ => ∫ x, u τ x *
      laplacian (LeviCivita (q τ)) (q τ) (χ n) x ∂μ τ) (fun _ => 0) atTop J ∧
    TendstoUniformlyOn (fun n τ => ∫ x, h τ x * (q τ).inner x
      (gradientFun (q τ) (χ n) x) (gradientFun (q τ) (u τ) x) ∂μ τ)
        (fun _ => 0) atTop J ∧
    TendstoUniformlyOn (fun n τ => ∫ x, v τ x * err n τ x ∂μ τ)
      (fun _ => 0) atTop J) := by
  refine ⟨canonical_complete_first_order_gaussian p g K hab hn hflow
      hcomplete hB hRm hDRm hKc hKd hδ hδT,
    canonical_complete_first_order_majorant p g K hab hn hflow
      hcomplete hB hRm hDRm hKc hKd hδ hδT,
    canonical_complete_first_order_tails p g K hab hn hflow
      hcomplete hB hRm hDRm hKc hKd hδ hδT,
    canonical_complete_laplacian_integrable p g K hab hn hflow
      hcomplete hB hRm hDRm hKc hKd hδ hδT,
    canonical_complete_laplacian_tails p g K hab hn hflow
      hcomplete hB hRm hDRm hKc hKd hδ hδT,
    canonical_complete_perelman_integrable_and_tails p g K hab hn hflow
      hcomplete hB hRm hDRm hKc hKd hδ hδT, ?_⟩
  intro s F η hs f hf hfc hfpos hF hfF hη hwindow
  exact canonical_complete_geometric_smooth_boundary_limits p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hs f hf hfc hfpos hF hfF hδ hη hwindow

end RicciFlow.Analysis.Heat.Evolving
