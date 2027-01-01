/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Manifold.SmoothLocalExtension
import CheegerColdingNaber.Geometry.Operator.GradientEnergySupport
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual compact smooth corrections of functions smooth only on a domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A compact cutoff inside the smooth locus gives an actual global compact
smooth correction; the resulting interpolation equals the target wherever the
cutoff is one and equals the original function outside the cutoff support. -/
theorem cutoff_correction_contMDiff {f h χ : M → ℝ} {U K : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (hχK : EqOn χ (fun _ => 1) K) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => χ x * (f x - h x)) ∧
    HasCompactSupport (fun x => χ x * (f x - h x)) ∧
    tsupport (fun x => χ x * (f x - h x)) ⊆ U ∧
    EqOn (fun x => h x + χ x * (f x - h x)) f K ∧
    EqOn (fun x => h x + χ x * (f x - h x)) h (tsupport χ)ᶜ := by
  have hs : tsupport (fun x => χ x * (f x - h x)) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  refine ⟨?_, hχc.mul_right, hs.trans hχU, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro x hx
    exact hχ.contMDiffAt.mul
      ((hf.sub hh).contMDiffAt (hU.mem_nhds (hχU (hs hx))))
  · intro x hx
    change h x + χ x * (f x - h x) = f x
    rw [hχK hx, one_mul, add_sub_cancel]
  · intro x hx
    change h x + χ x * (f x - h x) = h x
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, add_zero]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The square-mismatch cutoff cost is integrable even when the two functions
are only smooth on the cutoff's open neighborhood. -/
theorem integrable_cutoff_mismatch_cost [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f h χ : M → ℝ} {U : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    Integrable (fun x => (f x - h x) ^ 2 * normGradSqFun g χ x)
      (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc : ContinuousOn (fun x => (f x - h x) ^ 2 * normGradSqFun g χ x) U :=
    ((hf.continuousOn.sub hh.continuousOn).pow 2).mul
      (normGradSqFun_contMDiff g hχ).continuous.continuousOn
  have hs : Function.support (fun x => (f x - h x) ^ 2 * normGradSqFun g χ x) ⊆
      tsupport χ := by
    intro x hx
    by_contra hn
    have hz := gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp hn)
    exact hx (by simp only [normGradSqFun_def, hz, map_zero, mul_zero])
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    ((hc.mono hχU).integrableOn_compact hχc)
end DifferentialGeometry
