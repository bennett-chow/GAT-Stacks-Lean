/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.SignedCompactLipschitzGreen
import RicciFlow.Analysis.Sobolev.LipschitzProduct
import RicciFlow.Geometry.Operator.Gradient.SmoothPairing

/-! # First-order Green formulas with a compact weak cutoff -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact locally Lipschitz cutoff permits the full product Green formula
with arbitrary signed smooth weights. Every displayed term is integrable. -/
theorem weak_cutoff_weighted_green
    (g : SmoothRiemannianMetric I M) {χ h u : M → ℝ}
    (hχ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (χ ∘ (extChartAt I α).symm)) (hχc : HasCompactSupport χ)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => h x * g.inner x (gradientFun g χ x) (gradientFun g u x)) μ ∧
    Integrable (fun x => χ x * g.inner x (gradientFun g h x) (gradientFun g u x)) μ ∧
    Integrable (fun x => χ x * h x * laplacian (LeviCivita g) g u x) μ ∧
    (∫ x, χ x * h x * laplacian (LeviCivita g) g u x ∂μ) =
      -(∫ x, χ x * g.inner x (gradientFun g h x) (gradientFun g u x) ∂μ) -
      ∫ x, h x * g.inner x (gradientFun g χ x) (gradientFun g u x) ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hhc := Sobolev.chart_locallyLipschitz_of_contMDiff hh
  have hprod := Sobolev.chart_locallyLipschitz_mul hχ hhc
  have hg := green_identity_of_compact_locallyLipschitz g hprod hχc.mul_right hu
  have hPi : Integrable (fun x => χ x *
      g.inner x (gradientFun g h x) (gradientFun g u x)) μ :=
    ((Sobolev.continuous_of_chart_locallyLipschitz hχ).mul
      (contMDiff_gradient_pairing g hh hu).continuous).integrable_of_hasCompactSupport hχc.mul_right
  have he : (fun x =>
      g.inner x (gradientFun g (fun y => χ y * h y) x) (gradientFun g u x) -
        χ x * g.inner x (gradientFun g h x) (gradientFun g u x)) =ᵐ[μ]
      (fun x => h x * g.inner x (gradientFun g χ x) (gradientFun g u x)) := by
    filter_upwards [Sobolev.ae_gradient_product g hχ hhc] with x hx
    rw [hx]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, add_sub_cancel_left]
  have hQi := (hg.1.sub hPi).congr he
  refine ⟨hQi, hPi, hg.2.1, ?_⟩
  have hi := integral_congr_ae he
  rw [integral_sub hg.1 hPi, hg.2.2] at hi
  linarith only [hi]

/-- The compact weak-cutoff Green commutator contains only first derivatives
of the cutoff; its two smooth arguments may be signed and noncompact. -/
theorem weak_cutoff_green_commutator
    (g : SmoothRiemannianMetric I M) {χ h u : M → ℝ}
    (hχ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (χ ∘ (extChartAt I α).symm)) (hχc : HasCompactSupport χ)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, χ x * (h x * laplacian (LeviCivita g) g u x -
      u x * laplacian (LeviCivita g) g h x) ∂μ) =
      (∫ x, u x * g.inner x (gradientFun g χ x) (gradientFun g h x) ∂μ) -
      ∫ x, h x * g.inner x (gradientFun g χ x) (gradientFun g u x) ∂μ := by
  have h₁ := weak_cutoff_weighted_green g hχ hχc hh hu
  have h₂ := weak_cutoff_weighted_green g hχ hχc hu hh
  simp_rw [mul_sub, ← mul_assoc]
  rw [integral_sub h₁.2.2.1 h₂.2.2.1, h₁.2.2.2, h₂.2.2.2]
  have he : (fun x => χ x * g.inner x (gradientFun g u x) (gradientFun g h x)) =
      (fun x => χ x * g.inner x (gradientFun g h x) (gradientFun g u x)) :=
    funext fun x => congrArg (fun z => χ x * z) (g.symm x _ _)
  rw [he]
  ring

end RicciFlow.Analysis.Integration.ByParts
