/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.WeakCutoffVariation
import RicciFlow.Analysis.Integration.ByParts.WeakCutoffGreen
import RicciFlow.Geometry.Flow.RicciFlow.ReversedVolumeRate

/-! # Actual Ricci-volume pairing with a weak compact cutoff -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The compact weak-cutoff pairing for an inhomogeneous conjugate solution
has exactly two first-order boundary fluxes. Both smooth factors may be signed. -/
theorem weak_cutoff_ricci_pairing_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (v h S : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Ioo 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioo 0 (b - a) ×ˢ univ))
    (hS : ∀ τ ∈ Ioo 0 (b - a), Continuous (S τ))
    (hveq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => v s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (v τ) x -
        metricScalarAt (g (b - τ)) x * v τ x + S τ x) τ)
    (hheq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ)
    {χ : M → ℝ}
    (hχ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (χ ∘ (extChartAt I α).symm)) (hχc : HasCompactSupport χ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) :
    let q := g (b - τ)
    let μ := riemannianVolumeMeasure I M q
    HasDerivAt (fun s => ∫ x, χ x * (v s x * h s x)
      ∂riemannianVolumeMeasure I M (g (b - s)))
      ((∫ x, χ x * S τ x * h τ x ∂μ) +
        (∫ x, v τ x * q.inner x (gradientFun q χ x) (gradientFun q (h τ) x) ∂μ) -
        ∫ x, h τ x * q.inner x (gradientFun q χ x) (gradientFun q (v τ) x) ∂μ) τ := by
  let q := g (b - τ)
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hχcont := Sobolev.continuous_of_chart_locallyLipschitz hχ
  have hvs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v τ) :=
    hv.comp_contMDiff (f := fun x : M => (τ, x))
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hτ, mem_univ x⟩)
  have hhs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h τ) :=
    hh.comp_contMDiff (f := fun x : M => (τ, x))
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hτ, mem_univ x⟩)
  have hd := Integration.weak_cutoff_integral_hasDerivAt
    (fun s => g (b - s)) isOpen_Ioo
    ((reversed_ricci_flow_locally_smooth g hflow).mono Ioo_subset_Icc_self)
    (fun s x => v s x * h s x) (hv.mul hh) χ hχcont hχc hτ
  have hg₁ := Integration.ByParts.weak_cutoff_weighted_green q hχ hχc hhs hvs
  have hg₂ := Integration.ByParts.weak_cutoff_weighted_green q hχ hχc hvs hhs
  have hCi : Integrable (fun x => χ x *
      (h τ x * laplacian (LeviCivita q) q (v τ) x -
        v τ x * laplacian (LeviCivita q) q (h τ) x)) μ := by
    convert hg₁.2.2.1.sub hg₂.2.2.1 using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have hSi : Integrable (fun x => χ x * S τ x * h τ x) μ :=
    ((hχcont.mul (hS τ hτ)).mul hhs.continuous).integrable_of_hasCompactSupport
      (hχc.mul_right.mul_right)
  apply hd.congr_deriv
  calc
    _ = ∫ x, χ x * (h τ x * laplacian (LeviCivita q) q (v τ) x -
        v τ x * laplacian (LeviCivita q) q (h τ) x) + χ x * S τ x * h τ x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [deriv_fun_mul (hveq τ hτ x).differentiableAt (hheq τ hτ x).differentiableAt,
        (hveq τ hτ x).deriv, (hheq τ hτ x).deriv,
        reversed_ricci_volume_rate g hflow hτ x]
      dsimp only [q]
      ring
    _ = _ := by
      rw [integral_add hCi hSi,
        Integration.ByParts.weak_cutoff_green_commutator q hχ hχc hhs hvs]
      ring

end RicciFlow.Analysis.Entropy
