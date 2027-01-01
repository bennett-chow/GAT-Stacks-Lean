/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompactLipschitzGreen
import RicciFlow.Analysis.Manifold.AbsoluteValueEnergy

/-! # Green identity for signed compact locally Lipschitz tests -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Signed compact locally Lipschitz functions are valid actual Green tests.
Almost-everywhere differentiability is used explicitly for the signed split. -/
theorem green_identity_of_compact_locallyLipschitz
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hfc : HasCompactSupport f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g h x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => f x * laplacian (LeviCivita g) g h x)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (gradientFun g f x) (gradientFun g h x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, f x * laplacian (LeviCivita g) g h x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let a := fun x => |f x|
  let b := fun x => f x + a x
  have ha (α : M) : LocallyLipschitzOn (extChartAt I α).target
      (a ∘ (extChartAt I α).symm) := Manifold.locallyLipschitzOn_abs (hf α)
  have hb (α : M) : LocallyLipschitzOn (extChartAt I α).target
      (b ∘ (extChartAt I α).symm) := (hf α).add (ha α)
  have ha0 (x : M) : 0 ≤ a x := abs_nonneg _
  have hb0 (x : M) : 0 ≤ b x := by
    dsimp only [b, a]
    linarith only [neg_le_abs (f x)]
  have hga := green_identity_of_compact_nonneg_locallyLipschitz g ha hfc.abs ha0 hh
  have hgb := green_identity_of_compact_nonneg_locallyLipschitz g hb (hfc.add hfc.abs) hb0 hh
  have he : (fun x => g.inner x (gradientFun g b x) (gradientFun g h x) -
      g.inner x (gradientFun g a x) (gradientFun g h x)) =ᵐ[μ]
      (fun x => g.inner x (gradientFun g f x) (gradientFun g h x)) := by
    filter_upwards [Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hf,
      Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g ha] with x hx hy
    simp only [b, gradientFun_add g hx hy, map_add, add_apply, add_sub_cancel_right]
  have hp : Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g h x)) μ :=
    (hgb.1.sub hga.1).congr he
  have hl : Integrable (fun x => f x * laplacian (LeviCivita g) g h x) μ :=
    (hgb.2.1.sub hga.2.1).congr (Eventually.of_forall fun x => by
      change b x * _ - a x * _ = f x * _
      dsimp only [b]
      ring)
  refine ⟨hp, hl, ?_⟩
  have hleft := integral_congr_ae he
  rw [integral_sub hgb.1 hga.1, hgb.2.2, hga.2.2] at hleft
  have hright : (∫ x, b x * laplacian (LeviCivita g) g h x ∂μ) =
      (∫ x, f x * laplacian (LeviCivita g) g h x ∂μ) +
      ∫ x, a x * laplacian (LeviCivita g) g h x ∂μ := by
    dsimp only [b]
    simp_rw [add_mul]
    exact integral_add hl hga.2.1
  rw [hright] at hleft
  linarith only [hleft]

end RicciFlow.Analysis.Integration.ByParts
