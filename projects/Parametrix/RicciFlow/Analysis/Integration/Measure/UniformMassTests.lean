/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MonotoneTests
import Mathlib.Topology.UniformSpace.Dini

/-! # Uniform compact-test convergence after actual mass conservation -/

open MeasureTheory Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {Z X : Type*} [TopologicalSpace Z] [MeasurableSpace X]

/-- Once the same density has mass one, its increasing test integrals converge
uniformly on each compact parameter set where the actual test integrals are
continuous. This does not prove mass conservation or continuity of a heat kernel. -/
theorem uniform_integral_unit_tests_of_mass_one
    {S : Set Z} (hS : IsCompact S) (μ : Z → Measure X) (u : Z → X → ℝ)
    (hu : ∀ z ∈ S, Integrable (u z) (μ z))
    (hu0 : ∀ z ∈ S, ∀ᵐ x ∂μ z, 0 ≤ u z x)
    (hmass : ∀ z ∈ S, (∫ x, u z x ∂μ z) = 1)
    (h : ℕ → X → ℝ) (hh : ∀ n, StronglyMeasurable (h n))
    (hbound : ∀ n x, h n x ∈ Icc 0 1)
    (hmono : ∀ x, Monotone (fun n => h n x))
    (hlim : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 1))
    (hcont : ∀ n, ContinuousOn (fun z => ∫ x, u z x * h n x ∂μ z) S) :
    TendstoUniformlyOn (fun n z => ∫ x, u z x * h n x ∂μ z) (fun _ => 1) atTop S := by
  have hdata z hz := integral_monotone_unit_tests (hu z hz) (hu0 z hz)
    (fun n => (hh n).aestronglyMeasurable)
    (fun n => Eventually.of_forall (hbound n))
    (Eventually.of_forall hmono) (Eventually.of_forall hlim)
  apply Monotone.tendstoUniformlyOn_of_forall_tendsto hS hcont
    (fun z hz => (hdata z hz).2.2.2.1) continuousOn_const
  intro z hz
  simpa only [hmass z hz] using (hdata z hz).2.2.2.2
end RicciFlow.Analysis.Integration.Measure
