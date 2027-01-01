/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianFloorDomains
import RicciFlow.Geometry.Measure.CutoffTransport

/-!
# Actual compact cutoffs for a Gaussian floor density

The floor supplies its own density bound and flux domain. Fixed-source
capacity cutoffs then produce actual compactly supported fields with
integrable residuals converging in L1 to the uncut residual. No existence
of an uncut complete flow is needed for this approximation theorem.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Actual compact cutoffs preserve the Gaussian floor residual in L1. -/
theorem gaussian_floor_cutoff_residual_convergence
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y : C^∞⟮I, M; ℝ⟯) (μ : Measure M) [IsProbabilityMeasure μ]
    (τ : Measure ℝ) [IsFiniteMeasure τ]
    {K : Set ℝ} (hK : IsCompact K) (hτ : ∀ᵐ s ∂τ, s ∈ K)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (he₁ : Integrable (fun x => mvfderiv I X x (v x) - 1) μ)
    (he₂ : Integrable (fun x => mvfderiv I Y x (v x)) μ)
    (he₃ : Integrable (fun x => weightedDivergence g m v x + X x / 2) μ)
    (hd : Integrable (weightedDivergence g m v) μ)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) μ)
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂μ) atTop (𝓝 0))
    {A ε : ℝ} (hv : ∀ x, g.inner x (v x) (v x) ≤ A ^ 2) (hε : 0 < ε) :
    let q := initiallyNormalizedFloorDensity μ
      (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε
    (∀ j, IsCompact (tsupport
      (multiplySmoothVectorField (χ j) v : (x : M) → TangentSpace I x)) ∧
      Integrable (fun p : ℝ × M => continuityResidual g m
        (multiplySmoothVectorField (χ j) v) q p.1 p.2) (τ.prod μ)) ∧
    Tendsto (fun j => ∫ p : ℝ × M, |continuityResidual g m
      (multiplySmoothVectorField (χ j) v) q p.1 p.2 -
        continuityResidual g m v q p.1 p.2| ∂τ.prod μ) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ p : ℝ × M, |continuityResidual g m
      (multiplySmoothVectorField (χ j) v) q p.1 p.2| ∂τ.prod μ)
      atTop (𝓝 (∫ p : ℝ × M, |continuityResidual g m v q p.1 p.2| ∂τ.prod μ)) := by
  let w := fun s x => gaussianPlaneProfile a b s (X x, Y x)
  let q := initiallyNormalizedFloorDensity μ w ε
  obtain ⟨hR, hflux, W, _, hW⟩ := gaussian_floor_transport_domains
    g m v X Y μ τ hK hτ ha hb hca hcb han hbn he₁ he₂ he₃ hd hε
  have hw := contMDiff_gaussianPlaneProfile_comp ha hb (X.contMDiff.prodMk_space Y.contMDiff)
  have hq := contMDiff_initiallyNormalizedFloorDensity (I := I) μ (w := w) hw ε
  have hqW : ∀ᵐ p : ℝ × M ∂τ.prod μ, |q p.1 p.2| ≤ W :=
    (Measure.quasiMeasurePreserving_fst.ae hτ).mono fun p hp => hW p.1 hp p.2
  have hcut := tendsto_integral_abs_continuityResidual_cutoff_sub
    g m χ v μ τ hχ0 hχ1 hlim he he0 (abs_nonneg A)
    (by simpa only [sq_abs] using hv) hq hqW hflux
  have hnorm := tendsto_integral_abs_of_integral_abs_sub hR hcut.1 hcut.2
  exact ⟨fun j => ⟨isCompact_tsupport_multiplySmoothVectorField (χ j) (hχc j) v, hnorm.1 j⟩,
    hcut.2, hnorm.2⟩
end AnalyticMMP.TerminalMetric

