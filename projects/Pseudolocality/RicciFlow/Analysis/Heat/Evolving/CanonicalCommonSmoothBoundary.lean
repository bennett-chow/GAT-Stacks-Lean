/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalLiteralBoundaryErrors
import RicciFlow.Geometry.Flow.RicciFlow.CommonSmoothSlabCutoffs

/-! # Actual common smooth cutoff boundary limits from a reference proper function -/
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

/-- The actual same smooth cutoff sequence gives every literal boundary limit
for the canonical density and compact-data heat weight. Only existence of the
reference smooth proper function with bounded gradient and two-sided Hessian
remains an explicit geometric premise. -/
theorem canonical_complete_common_smooth_boundary_limits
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
    {s F δ η C : ℝ} (hs : s ∈ Ico a b) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hF : 0 ≤ F) (hfF : ∀ x, f x ≤ F)
    (hδ : 0 < δ) (hη : 0 < η) (hwindow : δ < b - s - η)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hproper : IsProperMap ρ)
    (hρ1 : ∀ x, 1 ≤ ρ x) (hC : 0 ≤ C)
    (hgrad : ∀ x, (g (s + η)).inner x (gradientFun (g (s + η)) ρ x)
      (gradientFun (g (s + η)) ρ x) ≤ C)
    (hhess : ∀ x, ∀ w : TangentSpace I x,
      |hessFun (g (s + η)) ρ x w w| ≤ C * (g (s + η)).inner x w w) :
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
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let χ := fun n : ℕ => fun x : M => smoothRelativeProfile (ρ x / (n + 1 : ℝ))
  have hcut := hflow.common_smooth_cutoffs_on_slab
    (by linarith [hs.1] : a < s + η) (by linarith : s + η < b - δ)
    (by linarith : b - δ < b) (hcomplete a ⟨le_rfl, hab.le⟩) (sq_nonneg B)
    (fun t ht x => (Real.sqrt_le_iff.mp (hRm t ht x)).2) hρ hproper hρ1 hC hgrad hhess
  obtain ⟨A, L, hA, hL, hbound⟩ := hcut.2.2
  refine ⟨fun n => ⟨(hcut.1 n).1, (hcut.1 n).2.1, (hcut.1 n).2.2.1⟩, hcut.2.1, ?_⟩
  apply canonical_complete_literal_boundary_errors p g K hab hn hflow hcomplete hB hRm hDRm
    hKc hKd hs f hf hfc hfpos hF hfF hδ hη hwindow.le χ hA hL
    (c := fun n => 1 / (n + 1 : ℝ)) (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hcut.1 n).1)
  · intro n τ hτ x
    have ht : b - τ ∈ Icc (s + η) (b - δ) :=
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hb := (Real.sqrt_le_iff.mp (hbound n (b - τ) ht x).1).2
    simpa only [χ, div_eq_mul_inv, one_mul] using hb
  · intro n τ hτ x
    have ht : b - τ ∈ Icc (s + η) (b - δ) :=
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    simpa only [χ, div_eq_mul_inv, one_mul] using (hbound n (b - τ) ht x).2

end RicciFlow.Analysis.Heat.Evolving
