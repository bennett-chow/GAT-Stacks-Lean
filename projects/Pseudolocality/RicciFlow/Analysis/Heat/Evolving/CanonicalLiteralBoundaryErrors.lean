/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalBoundaryL1
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteHeatWeight
import RicciFlow.Analysis.Integration.ByParts.SecondOrderCutoffError
import RicciFlow.Analysis.Integration.ByParts.UniformFlux

/-! # Literal boundary errors for one canonical kernel, heat weight and cutoff sequence -/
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

/-- The literal entropy, mass, first-order and Perelman cutoff boundary errors
all vanish uniformly for the same canonical kernel, actual compact-data heat
weight and common smooth cutoff sequence. The cutoff derivative estimates are
explicit inputs; no smooth-exhaustion existence theorem is hidden here. -/
theorem canonical_complete_literal_boundary_errors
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
    {s F δ η A L : ℝ} (hs : s ∈ Ico a b) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hF : 0 ≤ F) (hfF : ∀ x, f x ≤ F)
    (hδ : 0 < δ) (hη : 0 < η) (hwindow : δ ≤ b - s - η)
    (χ : ℕ → M → ℝ) {c : ℕ → ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hc : ∀ n, 0 ≤ c n) (hc0 : Tendsto c atTop (𝓝 0))
    (hχ : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ n))
    (hgradχ : ∀ n τ, τ ∈ Icc δ (b - s - η) → ∀ x,
      (g (b - τ)).inner x (gradientFun (g (b - τ)) (χ n) x)
        (gradientFun (g (b - τ)) (χ n) x) ≤ (A * c n) ^ 2)
    (hΔχ : ∀ n τ, τ ∈ Icc δ (b - s - η) → ∀ x,
      |laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (χ n) x| ≤ L * c n) :
    let q := fun τ => g (b - τ)
    let μ := fun τ => riemannianVolumeMeasure I M (q τ)
    let u := terminalDensity K p b
    let e := fun τ x => terminalPotential (Module.finrank ℝ E) K p b τ x * u τ x
    let v := fun τ => slicePerelmanV (q τ) (u τ) τ
    let h := fun τ => compactDataEvolution g K s f (b - τ)
    let J := Icc δ (b - s - η)
    let err := fun n τ x => h τ x * laplacian (LeviCivita (q τ)) (q τ) (χ n) x +
      2 * (q τ).inner x (gradientFun (q τ) (χ n) x) (gradientFun (q τ) (h τ) x)
    TendstoUniformlyOn (fun n τ => ∫ x, e τ x * err n τ x ∂μ τ)
      (fun _ => 0) atTop J ∧
    TendstoUniformlyOn (fun n τ => ∫ x, u τ x *
      laplacian (LeviCivita (q τ)) (q τ) (χ n) x ∂μ τ) (fun _ => 0) atTop J ∧
    TendstoUniformlyOn (fun n τ => ∫ x, h τ x * (q τ).inner x
      (gradientFun (q τ) (χ n) x) (gradientFun (q τ) (u τ) x) ∂μ τ)
        (fun _ => 0) atTop J ∧
    TendstoUniformlyOn (fun n τ => ∫ x, v τ x * err n τ x ∂μ τ)
      (fun _ => 0) atTop J := by
  dsimp only
  let q := fun τ => g (b - τ)
  let u := terminalDensity K p b
  let e := fun τ x => terminalPotential (Module.finrank ℝ E) K p b τ x * u τ x
  let v := fun τ => slicePerelmanV (q τ) (u τ) τ
  let h := fun τ => compactDataEvolution g K s f (b - τ)
  let J := Icc δ (b - s - η)
  have hδT : δ ≤ b - a := by linarith [hs.1]
  have ht (τ : ℝ) (hτ : τ ∈ J) : b - τ ∈ Ioc s b := by
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hsub : J ⊆ Icc δ (b - a) := by
    intro τ hτ
    exact ⟨hτ.1, by linarith [hτ.2, hs.1]⟩
  obtain ⟨C, _, hC⟩ := canonical_complete_boundary_L1_bounds p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨_, hhs, hhF, _, _, hhgrad, _⟩ := canonical_complete_heat_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hF hfF
  have hhM (τ : ℝ) (hτ : τ ∈ J) :
      AEStronglyMeasurable (h τ) (riemannianVolumeMeasure I M (q τ)) :=
    (hhs.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨ht τ hτ, mem_univ x⟩)).continuous.aestronglyMeasurable
  have hhB (τ : ℝ) (hτ : τ ∈ J) (x : M) : |h τ x| ≤ F := by
    have hb := hhF (b - τ) (Ioc_subset_Icc_self (ht τ hτ)) x
    exact (abs_of_nonneg hb.1).trans_le hb.2
  let G := Real.sqrt (2 * Real.exp (b - a) * F ^ 2 / η)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hhG (τ : ℝ) (hτ : τ ∈ J) (x : M) :
      (q τ).inner x (gradientFun (q τ) (h τ) x) (gradientFun (q τ) (h τ) x) ≤ G ^ 2 := by
    have he := hhgrad (b - τ) (ht τ hτ) x
    have hq0 := metric_inner_self_nonneg (q τ) x (gradientFun (q τ) (h τ) x)
    have hb : η * (q τ).inner x (gradientFun (q τ) (h τ) x)
        (gradientFun (q τ) (h τ) x) ≤ 2 * Real.exp (b - a) * F ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith [hτ.2]) hq0).trans he
    dsimp only [G]
    rw [Real.sq_sqrt (by positivity)]
    exact (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using hb)
  have hE := tendstoUniformlyOn_second_order_cutoff_error q J χ h e hA hF hG hL
    hc hc0 hχ hhM hhB hgradχ hhG hΔχ
    (fun τ hτ => (hC τ (hsub hτ)).2.1.1) (fun τ hτ => (hC τ (hsub hτ)).2.1.2)
  have hV := tendstoUniformlyOn_second_order_cutoff_error q J χ h v hA hF hG hL
    hc hc0 hχ hhM hhB hgradχ hhG hΔχ
    (fun τ hτ => (hC τ (hsub hτ)).2.2.2.1)
    (fun τ hτ => (hC τ (hsub hτ)).2.2.2.2)
  have hFlux := tendstoUniformlyOn_weighted_gradient_flux q J χ h u hA hF hc hc0
    hhM hhB hgradχ (fun τ hτ => (hC τ (hsub hτ)).2.2.1.1)
    (fun τ hτ => (hC τ (hsub hτ)).2.2.1.2)
  have hU := tendstoUniformlyOn_second_order_cutoff_error q J χ (fun _ _ => 1) u
    hA (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 0) hL hc hc0 hχ
    (fun _ _ => aestronglyMeasurable_const) (by intro τ hτ x; norm_num)
    hgradχ (by
      intro τ hτ x
      change (q τ).inner x (gradientFun (q τ) (fun _ : M => (1 : ℝ)) x)
        (gradientFun (q τ) (fun _ : M => (1 : ℝ)) x) ≤ (0 : ℝ) ^ 2
      rw [gradientFun_const]
      simp only [map_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), le_refl])
    hΔχ (fun τ hτ => (hC τ (hsub hτ)).1.1)
    (fun τ hτ => (hC τ (hsub hτ)).1.2)
  refine ⟨hE, ?_, hFlux, hV⟩
  simpa only [gradientFun_const, map_zero, mul_zero, add_zero, one_mul] using hU

end RicciFlow.Analysis.Heat.Evolving
