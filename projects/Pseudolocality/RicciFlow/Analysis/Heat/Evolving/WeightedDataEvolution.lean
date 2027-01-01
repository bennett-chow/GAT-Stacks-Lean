/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMassEvolution

/-! # Compact cutoffs of integrable nonnegative heat data -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {s b t : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact unit cutoffs of possibly unbounded nonnegative data converge
through the actual kernel integrals. The weighted integrability is explicit. -/
theorem compactDataEvolution_cutoff_tendsto
    {F : M → ℝ} (hF : ∀ x, 0 ≤ F x)
    (hpos : ∀ r ∈ Ioc s b, ∀ x y, 0 ≤ K x r y s)
    (hi : ∀ r ∈ Ioc s b, ∀ x,
      Integrable (fun y => K x r y s * F y) (riemannianVolumeMeasure I M (g s)))
    {f : ℕ → M → ℝ} (hf : ∀ n, Continuous (f n))
    (hb : ∀ n x, f n x ∈ Icc 0 1) (hmono : ∀ x, Monotone (fun n => f n x))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 1))
    (ht : t ∈ Ioc s b) (x : M) :
    (∀ n, 0 ≤ compactDataEvolution g K s (fun y => f n y * F y) t x) ∧
      (∀ n, compactDataEvolution g K s (fun y => f n y * F y) t x ≤
        compactDataEvolution g K s F t x) ∧
      Monotone (fun n => compactDataEvolution g K s (fun y => f n y * F y) t x) ∧
      Tendsto (fun n => compactDataEvolution g K s (fun y => f n y * F y) t x) atTop
        (𝓝 (compactDataEvolution g K s F t x)) := by
  have hh := RicciFlow.Analysis.Integration.Measure.integral_monotone_unit_tests
    (hi t ht x) (Eventually.of_forall (fun y => mul_nonneg (hpos t ht x y) (hF y)))
    (fun n => (hf n).aestronglyMeasurable)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hmono)
    (Eventually.of_forall hlim)
  simpa only [compactDataEvolution, ite_eq_right (ne_of_gt ht.1), mul_assoc, mul_left_comm,
    mul_comm] using hh.2

end RicciFlow.Analysis.Heat.Evolving
