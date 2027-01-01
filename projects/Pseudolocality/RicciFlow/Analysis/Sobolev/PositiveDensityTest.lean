/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactEnergy
import DifferentialGeometry.Analysis.Calculus.ContDiff.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The compact entropy test of a positive smooth density -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth scalar functions are locally Lipschitz in every original chart. -/
theorem chart_locallyLipschitz_of_contMDiff {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : M) :
    LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm) := by
  have h := hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) α)
  exact h.contDiffOn.of_le (by simp) |>.locallyLipschitzOn_of_isOpen (isOpen_extChartAt_target α)

/-- The actual square-root test inherits local Lipschitz regularity, compact
support, support inclusion and the exact squared-mass integrand. -/
theorem positive_density_test_properties {u η : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, 0 < u x)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (η ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport η) :
    let ψ := fun x => Real.sqrt (u x) * η x
    (∀ α : M, LocallyLipschitzOn (extChartAt I α).target (ψ ∘ (extChartAt I α).symm)) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport η ∧
    (∀ x, ψ x ^ 2 = u x * η x ^ 2) := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (u x)) := by
    intro x
    exact (Real.contDiffAt_sqrt (hu0 x).ne').contMDiffAt.comp x (hu x)
  refine ⟨?_, hc.mul_left, tsupport_mul_subset_right, ?_⟩
  · intro α
    rw [locallyLipschitzOn_iff_restrict]
    have hmul : LocallyLipschitz (fun p : ℝ × ℝ => p.1 * p.2) :=
      (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2)).locallyLipschitz
    exact hmul.comp ((chart_locallyLipschitz_of_contMDiff hs α).restrict.prodMk (hη α).restrict)
  · intro x
    rw [mul_pow, Real.sq_sqrt (hu0 x).le]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual square-root test has mass between zero and the density's mass.
The underlying manifold volume may be infinite. -/
theorem positive_density_test_mass (g : SmoothRiemannianMetric I M) {u η : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, 0 < u x)
    (hui : Integrable u (riemannianVolumeMeasure (I := I) (M := M) g))
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (η ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport η) (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let ψ := fun x => Real.sqrt (u x) * η x
    Integrable (fun x => ψ x ^ 2) μ ∧
    0 ≤ (∫ x, ψ x ^ 2 ∂μ) ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ ∫ x, u x ∂μ := by
  obtain ⟨hp, hpc, _, he⟩ := positive_density_test_properties hu hu0 hη hc
  have hi := (integrable_energy_mass_entropy g hp hpc).2.1
  refine ⟨hi, integral_nonneg (fun x => sq_nonneg _), integral_mono hi hui ?_⟩
  intro x
  dsimp only
  rw [he x]
  exact mul_le_of_le_one_right (hu0 x).le (by nlinarith [(hrange x).1, (hrange x).2])

end RicciFlow.Analysis.Sobolev
