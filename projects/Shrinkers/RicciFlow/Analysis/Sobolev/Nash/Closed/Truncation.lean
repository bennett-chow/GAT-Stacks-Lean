/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Nash.Closed.LipschitzEnergy
import RicciFlow.Analysis.Sobolev.Truncation.Energy
import RicciFlow.Analysis.Sobolev.Truncation.Mass

/-! # Buffered level-volume recurrence from the actual heat kernel -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual local diagonal heat bound gives a level-volume recurrence with
an explicit support buffer `c < a`. The band energy and clipped mass refer to
the same original function, metric and canonical measure. -/
theorem closed_buffered_truncation_energy (g : SmoothRiemannianMetric I M)
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    {c a b : ℝ} (hc : 0 ≤ c) (hca : c < a) (hab : a ≤ b)
    {C p T : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hT : 0 < T)
    (hdiag : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ Function.support f,
      heatKernel g t x x ≤ C * t ^ (-p)) :
    (b - a) ^ 2 * (riemannianVolumeMeasure I M g).real {x | b < f x} ≤
      (2 ^ (p + 1) * C * (riemannianVolumeMeasure I M g).real {x | c < f x}) ^ p⁻¹ *
        ((∫ x in {x | a < f x ∧ f x < b}, normGradSqFun g f x
          ∂riemannianVolumeMeasure I M g) +
        (∫ x, levelTruncation a b (f x) ^ 2 ∂riemannianVolumeMeasure I M g) / T) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hfc := continuous_of_chart_locallyLipschitz hf
  have hcomp : HasCompactSupport f := HasCompactSupport.of_compactSpace f
  have hclip (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun x => levelTruncation a b (f x)) ∘ (extChartAt I α).symm) :=
    locallyLipschitzOn_levelTruncation (hf α) a b
  have hsupport : tsupport (fun x => levelTruncation a b (f x)) ⊆ {x | c < f x} :=
    fun _ hx => hca.trans_le (tsupport_levelTruncation_subset hfc hab hx)
  have he := closed_lipschitz_energy_of_local_diagonal_bound g
    (isOpen_lt continuous_const hfc) hclip
    (hasCompactSupport_levelTruncation hcomp (hc.trans hca.le) hab)
    hsupport hC hp hT (fun t ht htT x hx => hdiag t ht htT x (by
      change f x ≠ 0
      exact (hc.trans_lt hx).ne'))
  have him : Integrable (fun x => levelTruncation a b (f x) ^ 2) μ :=
    integrable_sq_levelTruncation hfc.measurable
      (integrable_energy_mass_entropy g hf hcomp).2.1 (hc.trans hca.le) hab
  have hlo := superlevel_mass_le_integral_levelTruncation_sq hfc.measurable hab
    (measure_ne_top μ _) him
  rw [(integral_energy_levelTruncation g hf hcomp hab).2] at he
  exact hlo.trans he

end RicciFlow.Analysis.Sobolev
