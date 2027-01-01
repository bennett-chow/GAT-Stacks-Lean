/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanIntegrability

/-! # One uniform L1 bound for the actual canonical cutoff-boundary densities -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Flow RicciFlow.Analysis.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Density, signed entropy, actual gradient norm and signed Perelman density
of the same canonical kernel have one uniform L1 bound, including the oldest
face. This bound is independent of any heat-weight start time. -/
theorem canonical_complete_boundary_L1_bounds
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b B B₁ : ℝ} (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t)) (hB : 0 ≤ B)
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
    ∃ C > (0 : ℝ), ∀ τ ∈ Icc δ (b - a),
      let q := g (b - τ)
      let μ := riemannianVolumeMeasure I M q
      let u := terminalDensity K p b τ
      let e := fun x => terminalPotential (Module.finrank ℝ E) K p b τ x * u x
      let N := fun x => Real.sqrt (q.inner x (gradientFun q u x) (gradientFun q u x))
      let v := slicePerelmanV q u τ
      (Integrable u μ ∧ (∫ x, |u x| ∂μ) ≤ C) ∧
      (Integrable e μ ∧ (∫ x, |e x| ∂μ) ≤ C) ∧
      (Integrable N μ ∧ (∫ x, N x ∂μ) ≤ C) ∧
      (Integrable v μ ∧ (∫ x, |v x| ∂μ) ≤ C) := by
  obtain ⟨_, hp, _⟩ := canonical_complete_density_inputs p g K hab hn
    hflow hcomplete hB hRm hKc hKd
  obtain ⟨_, hcomponents, _⟩ := canonical_complete_first_order_tails p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨W, _, _, _, hW⟩ := canonical_complete_first_order_majorant p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨⟨CV, hCV, hV⟩, _⟩ := canonical_complete_perelman_integrable_and_tails p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  let CW := ∫ x, W x ∂riemannianVolumeMeasure I M (g b)
  have hWC : CW ≤ |CW| + CV :=
    (le_abs_self _).trans (le_add_of_nonneg_right hCV.le)
  refine ⟨|CW| + CV, add_pos_of_nonneg_of_pos (abs_nonneg _) hCV, ?_⟩
  intro τ hτ
  have hpos := hp τ ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hi := hcomponents τ hτ
  have hw := hW τ hτ
  have hb := fun x => (terminal_first_order_control_bounds g K p b τ x (hpos x)).2
  refine ⟨⟨hi.1, ?_⟩, ⟨hi.2.1, ?_⟩, ⟨hi.2.2.2, ?_⟩,
    ⟨(hV τ hτ).1, (hV τ hτ).2.trans (le_add_of_nonneg_left (abs_nonneg _))⟩⟩
  · exact ((integral_mono hi.1.abs hw.1 (fun x => (hb x).1)).trans hw.2).trans hWC
  · exact ((integral_mono hi.2.1.abs hw.1 (fun x => (hb x).2.1)).trans hw.2).trans hWC
  · exact ((integral_mono hi.2.2.2 hw.1
      (fun x => (le_abs_self _).trans (hb x).2.2.2)).trans hw.2).trans hWC

end RicciFlow.Analysis.Heat.Evolving
