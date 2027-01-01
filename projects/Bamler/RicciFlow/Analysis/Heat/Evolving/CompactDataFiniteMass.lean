/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactAdjointDef
import RicciFlow.Analysis.Heat.Evolving.CompleteHeatWeightDuality
import RicciFlow.Analysis.IntegralKernel.SignedBoundedFubini

/-! # Finite mass of actual compact-data heat evolution -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform later-variable mass bound makes the actual heat evolution
of a nonnegative compact datum integrable in the later slice volume. This
proves finite heat-weight mass without finite ambient volume. -/
theorem compactDataEvolution_integrable_of_later_mass
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t C : ℝ}
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKpos : ∀ x y, 0 ≤ K x t y s)
    (hmass : ∀ y, Integrable (fun x => K x t y s) (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, K x t y s ∂riemannianVolumeMeasure I M (g t)) ≤ C)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {f : M → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfpos : ∀ x, 0 ≤ f x) :
    Integrable (compactDataEvolution g K s f t) (riemannianVolumeMeasure I M (g t)) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M (g s)
  let ν := riemannianVolumeMeasure I M (g t)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hif : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
  have hkc : Continuous (fun z : M × M => K z.2 t z.1 s) :=
    hKc.comp_continuous ((continuous_const.prodMk continuous_snd).prodMk
      (continuous_const.prodMk continuous_fst)) (fun _ => ⟨has, hst, htb⟩)
  have hm : AEStronglyMeasurable (fun z : M × M => f z.1 * (K z.2 t z.1 s * 1))
      (μ.prod ν) := by
    have hcont : Continuous (fun z : M × M => f z.1 * (K z.2 t z.1 s * 1)) :=
      (hf.comp continuous_fst).mul (hkc.mul continuous_const)
    exact hcont.aestronglyMeasurable
  have hi := RicciFlow.Analysis.IntegralKernel.nonnegative_bounded_kernel_integrable
    f (fun y x => K x t y s) (fun _ => (1 : ℝ)) hif hfpos
    (fun y => by simpa only [mul_one] using (hmass y).1)
    (fun y x => by simpa only [mul_one] using hKpos x y)
    (fun y => by simpa only [mul_one] using (hmass y).2) hm
  apply hi.integral_prod_right.congr
  filter_upwards with x
  simp only [compactDataEvolution, ite_eq_right hst.ne', mul_one, μ]
  apply integral_congr_ae
  filter_upwards with y
  ring

end RicciFlow.Analysis.Heat.Evolving
