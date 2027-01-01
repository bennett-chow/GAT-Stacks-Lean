/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataRegularity
import RicciFlow.Analysis.Integration.Measure.KernelMassTestBound

/-! # The same compact-data evolution retains its exact datum amplitude bound -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t B : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Nonnegativity and the earlier mass bound give the exact original compact-data
amplitude bound on the whole closed slab, before mass conservation is proved. -/
theorem compactDataEvolution_abs_le
    (hpos : ∀ r ∈ Ioc s b, ∀ x y, 0 ≤ K x r y s)
    (hmass : ∀ r ∈ Ioc s b, ∀ x,
      Integrable (fun y => K x r y s) (riemannianVolumeMeasure I M (g s)) ∧
      (∫ y, K x r y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hB : 0 ≤ B) (hfb : ∀ x, |f x| ≤ B) (ht : t ∈ Icc s b) (x : M) :
    |compactDataEvolution g K s f t x| ≤ B := by
  by_cases hts : t = s
  · simpa only [compactDataEvolution, hts, ite_true] using hfb x
  · have ht' : t ∈ Ioc s b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hts), ht.2⟩
    obtain ⟨hi, hm⟩ := hmass t ht' x
    have hp := hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hc
    simpa only [compactDataEvolution, ite_eq_right hts] using
      RicciFlow.Analysis.Integration.Measure.abs_integral_kernel_mul_le
        (hpos t ht' x) hi hm hB hfb hp

end RicciFlow.Analysis.Heat.Evolving
