/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.PositiveDensityTest
import RicciFlow.Analysis.Integration.Measure.Rademacher

/-! # Products of chartwise locally Lipschitz functions -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Products preserve local Lipschitz regularity in the original charts. -/
theorem chart_locallyLipschitz_mul {f h : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hh : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (h ∘ (extChartAt I α).symm)) :
    ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      ((fun x => f x * h x) ∘ (extChartAt I α).symm) := by
  intro α
  rw [locallyLipschitzOn_iff_restrict]
  have hmul : LocallyLipschitz (fun p : ℝ × ℝ => p.1 * p.2) :=
    (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2)).locallyLipschitz
  exact hmul.comp ((hf α).restrict.prodMk (hh α).restrict)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The actual weak gradient product rule holds almost everywhere in actual
metric volume. No pointwise differentiability at cut loci is asserted. -/
theorem ae_gradient_product (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hh : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (h ∘ (extChartAt I α).symm)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      gradientFun g (fun y => f y * h y) x =
        f x • gradientFun g h x + h x • gradientFun g f x := by
  filter_upwards [Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hf,
    Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hh] with x hx hy
  exact gradientFun_mul g hx hy

end RicciFlow.Analysis.Sobolev
