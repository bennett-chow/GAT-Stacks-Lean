/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataBound
import RicciFlow.Analysis.Integration.Measure.MonotoneTests
import RicciFlow.Analysis.Parabolic.KernelMassInitialContinuity
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! # The actual mass as a limit of compact-data evolutions -/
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

/-- The actual earlier-variable kernel mass, assigned its intended value one
at the initial face. Initial continuity is a theorem, not part of this definition. -/
def kernelMassEvolution (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) : ℝ :=
  if t = s then 1 else ∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)

/-- Actual compact-data integrals increase to the actual mass. Monotonicity is
in the test index on the fixed original manifold; the kernel does not vary. -/
theorem compactDataEvolution_monotone_tendsto_mass
    (hpos : ∀ r ∈ Ioc s b, ∀ x y, 0 ≤ K x r y s)
    (hi : ∀ r ∈ Ioc s b, ∀ x,
      Integrable (fun y => K x r y s) (riemannianVolumeMeasure I M (g s)))
    {f : ℕ → M → ℝ} (hf : ∀ n, Continuous (f n))
    (hb : ∀ n x, f n x ∈ Icc 0 1) (hmono : ∀ x, Monotone (fun n => f n x))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 1))
    (ht : t ∈ Icc s b) (x : M) :
    (∀ n, 0 ≤ compactDataEvolution g K s (f n) t x) ∧
      (∀ n, compactDataEvolution g K s (f n) t x ≤ kernelMassEvolution g K s t x) ∧
      Monotone (fun n => compactDataEvolution g K s (f n) t x) ∧
      Tendsto (fun n => compactDataEvolution g K s (f n) t x) atTop
        (𝓝 (kernelMassEvolution g K s t x)) := by
  by_cases hts : t = s
  · simpa only [compactDataEvolution, kernelMassEvolution, hts, ite_true] using
      And.intro (fun n => (hb n x).1) ⟨fun n => (hb n x).2, hmono x, hlim x⟩
  · have ht' : t ∈ Ioc s b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hts), ht.2⟩
    have hh := RicciFlow.Analysis.Integration.Measure.integral_monotone_unit_tests
      (hi t ht' x) (Eventually.of_forall (hpos t ht' x))
      (fun n => (hf n).aestronglyMeasurable)
      (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hmono)
      (Eventually.of_forall hlim)
    simpa only [compactDataEvolution, kernelMassEvolution, ite_eq_right hts] using hh.2

/-- The actual mass stays between zero and one throughout its closed slab,
using only the previously established subprobability bound. -/
theorem kernelMassEvolution_mem_Icc
    (hpos : ∀ r ∈ Ioc s b, ∀ x y, 0 ≤ K x r y s)
    (hm : ∀ r ∈ Ioc s b, ∀ x,
      (∫ y, K x r y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1)
    (ht : t ∈ Icc s b) (x : M) : kernelMassEvolution g K s t x ∈ Icc 0 1 := by
  by_cases hts : t = s
  · simp [kernelMassEvolution, hts]
  · have ht' : t ∈ Ioc s b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hts), ht.2⟩
    simpa only [kernelMassEvolution, ite_eq_right hts, mem_Icc] using
      And.intro (integral_nonneg (hpos t ht' x)) (hm t ht' x)

/-- Fixed compact smooth tests and their affine initial errors prove joint
initial continuity of the actual mass at every original point. Conservation
and the mass heat equation are not assumed. -/
theorem continuousWithinAt_kernelMassEvolution_initial
    (hsb : s ≤ b)
    (hpos : ∀ r ∈ Ioc s b, ∀ x y, 0 ≤ K x r y s)
    (hi : ∀ r ∈ Ioc s b, ∀ x,
      Integrable (fun y => K x r y s) (riemannianVolumeMeasure I M (g s)))
    (hm : ∀ r ∈ Ioc s b, ∀ x,
      (∫ y, K x r y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1)
    (hbarrier : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∃ D : ℝ, ∀ t ∈ Ioc s b, ∀ x,
        |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s))
    (x : M) : ContinuousWithinAt (Function.uncurry (kernelMassEvolution g K s))
      (Icc s b ×ˢ univ) (s, x) := by
  obtain ⟨f, hf, hc, hone, _, hb⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) (isCompact_singleton (x := x)) isOpen_univ (subset_univ {x})
  obtain ⟨D, hD⟩ := hbarrier f hf hc
  have hone' : f =ᶠ[𝓝 x] fun _ => 1 := by
    rw [nhdsSet_singleton] at hone
    filter_upwards [hone] with y hy
    exact hy
  exact RicciFlow.Analysis.Parabolic.kernel_mass_continuousWithinAt_initial_of_test
    (riemannianVolumeMeasure I M (g s)) (fun t x y => K x t y s) hsb hi
    (fun t ht x => Eventually.of_forall (hpos t ht x)) hm f hf.continuous.aestronglyMeasurable
    (fun y => hb ⟨y, rfl⟩) hone' hD

end RicciFlow.Analysis.Heat.Evolving
