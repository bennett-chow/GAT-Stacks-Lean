/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.HeatPotentials
import RicciFlow.Analysis.Heat.Evolving.KernelComposition
/-! # Actual canonical heat-score means and initial moments

Centering holds at every physical time including both endpoints. The second
moment is the actual same-kernel integral, with factor exactly twice the gap.
-/
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}

variable {s : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
namespace RicciFlow.Bamler.Score
include hK has hst htb
/-- The same-kernel mean vanishes throughout the closed physical interval. -/
theorem canonicalHeatScore_centered (x : M) (v : TangentSpace I x)
    {r : ℝ} (hr : r ∈ Icc s t) :
    (∫ y, canonicalHeatScore g K s t x v r y ∂conjugateKernelMeasure g K t x r) = 0 := by
  simp only [canonicalHeatScore, integral_const_mul]
  rcases hr.1.eq_or_lt with he | hsr
  · subst r
    simp only [kernelEvolution_self]
    rw [kernelScore_centered hK has hst htb, mul_zero]
  · rw [hK.integral_kernelEvolution has hsr hr.2 htb _
      (kernelScore_contMDiff hK has hst htb x v).continuous x,
      (kernelEvolution_frozen_score hK has hst htb x v).1, mul_zero]
omit [I.Boundaryless] in
/-- Actual initial second moment is twice the positive gap times the Fisher form. -/
theorem canonicalHeatScore_initial_secondMoment (x : M) (v : TangentSpace I x) :
    (∫ y, (canonicalHeatScore g K s t x v s y) ^ 2
      ∂conjugateKernelMeasure g K t x s) =
        2 * (t - s) * kernelFisherForm hK has hst htb x v v := by
  simp_rw [canonicalHeatScore_initial, mul_pow]
  rw [integral_const_mul, kernelFisherForm_apply]
  simp only [pow_two]
  ring
include hg hSR in
/-- A terminal unit direction has normalized initial second moment at most two. -/
theorem canonicalHeatScore_initial_secondMoment_le (x : M) (v : TangentSpace I x)
    (hv : (g t).inner x v v = 1) :
    (1 / (t - s)) * (∫ y, (canonicalHeatScore g K s t x v s y) ^ 2
      ∂conjugateKernelMeasure g K t x s) ≤ 2 := by
  rw [canonicalHeatScore_initial_secondMoment hK has hst htb]
  have hf := kernelFisherForm_le_metric hK hg has hst htb hSR x v
  rw [hv] at hf
  have he : (1 / (t - s)) * (2 * (t - s) * kernelFisherForm hK has hst htb x v v) =
      2 * kernelFisherForm hK has hst htb x v v := by
    field_simp [(sub_pos.mpr hst).ne']
  rw [he]
  linarith
end RicciFlow.Bamler.Score
