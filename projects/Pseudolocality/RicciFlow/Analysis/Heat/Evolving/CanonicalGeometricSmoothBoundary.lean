/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteSmoothDistanceExhaustionHessian
import RicciFlow.Analysis.Heat.Evolving.CanonicalCommonSmoothBoundary

/-! # Actual common smooth cutoff boundary limits from complete Ricci-flow geometry -/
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

open RicciFlow.Analysis.Integration.ByParts

open RicciFlow.Analysis.Cutoff

/-- Actual complete bounded-curvature Ricci-flow geometry constructs the
reference smooth proper function and one common cutoff sequence giving all four
literal canonical boundary limits. No exhaustion or Hessian-bound premise remains. -/
theorem canonical_complete_geometric_smooth_boundary_limits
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
    {s F δ η : ℝ} (hs : s ∈ Ico a b) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hF : 0 ≤ F) (hfF : ∀ x, f x ≤ F)
    (hδ : 0 < δ) (hη : 0 < η) (hwindow : δ ≤ b - s - η)
    : ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧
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
      (fun _ => 0) atTop J := by
  obtain ⟨C, G, H₀, hC, hG, hH, ρ, hρ, hproper, hgrad, hhess, hcmp⟩ :=
    exists_complete_smooth_distance_exhaustion_with_hessian_at_interior p g
      (by linarith [hs.1] : a < s + η / 2) (by linarith : s + η / 2 < b)
      hn hflow hcomplete hB hRm
  have hρ1 (x : M) : 1 ≤ ρ x := by
    have hd := ENNReal.toReal_nonneg (a := riemannianEDistOf (g b) p x)
    linarith [(hcmp x).1]
  refine ⟨ρ, hρ, hproper, hρ1, ?_⟩
  have hlimits := canonical_complete_common_smooth_boundary_limits p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hs f hf hfc hfpos hF hfF hδ (by positivity : 0 < η / 2)
    (by linarith : δ < b - s - η / 2)
    hρ hproper hρ1 (show 0 ≤ max G H₀ from hG.le.trans (le_max_left _ _))
    (fun x => (hgrad x).trans (le_max_left _ _))
    (fun x v => (hhess x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (metric_inner_self_nonneg (g (s + η / 2)) x v)))
  have hsub : Icc δ (b - s - η) ⊆ Icc δ (b - s - η / 2) := by
    intro τ hτ
    exact ⟨hτ.1, by linarith [hτ.2]⟩
  rcases hlimits with ⟨hcut, hcompact, h₁, h₂, h₃, h₄⟩
  exact ⟨hcut, hcompact, h₁.mono hsub, h₂.mono hsub, h₃.mono hsub, h₄.mono hsub⟩

end RicciFlow.Analysis.Heat.Evolving
