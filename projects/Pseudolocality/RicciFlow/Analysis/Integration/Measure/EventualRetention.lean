/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.UniformMassTests

/-! # Actual approximant tails: choose the compact test before the approximant -/

open MeasureTheory Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {Z X : Type*} [TopologicalSpace Z] [MeasurableSpace X]

/-- Conservation and fixed-test convergence imply eventual retention uniformly
on a compact parameter set. The approximating spaces and measures may vary; only
the test index is monotone. The approximant index is chosen after the test. -/
theorem eventual_uniform_retention_of_fixed_test_convergence
    {S : Set Z} (hS : IsCompact S) (μ : Z → Measure X) (u : Z → X → ℝ)
    (hu : ∀ z ∈ S, Integrable (u z) (μ z))
    (hu0 : ∀ z ∈ S, ∀ᵐ x ∂μ z, 0 ≤ u z x)
    (hmass : ∀ z ∈ S, (∫ x, u z x ∂μ z) = 1)
    (h : ℕ → X → ℝ) (hh : ∀ n, StronglyMeasurable (h n))
    (hbound : ∀ n x, h n x ∈ Icc 0 1)
    (hmono : ∀ x, Monotone (fun n => h n x))
    (hlim : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 1))
    (hcont : ∀ n, ContinuousOn (fun z => ∫ x, u z x * h n x ∂μ z) S)
    {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)]
    (ν : ∀ j, Z → Measure (Y j)) (v : ∀ j, Z → Y j → ℝ)
    (q : ∀ j, ℕ → Y j → ℝ)
    (hv : ∀ j z, z ∈ S → Integrable (v j z) (ν j z))
    (hv0 : ∀ j z, z ∈ S → ∀ᵐ y ∂ν j z, 0 ≤ v j z y)
    (hvmass : ∀ j z, z ∈ S → (∫ y, v j z y ∂ν j z) ≤ 1)
    (hq : ∀ j n, StronglyMeasurable (q j n))
    (hqbound : ∀ j n y, q j n y ∈ Icc 0 1)
    (hfixed : ∀ n, TendstoUniformlyOn
      (fun j z => ∫ y, v j z y * q j n y ∂ν j z)
      (fun z => ∫ x, u z x * h n x ∂μ z) atTop S) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∃ j₀, ∀ j ≥ j₀, ∀ z ∈ S,
      0 ≤ ∫ y, v j z y * (1 - q j n y) ∂ν j z ∧
      (∫ y, v j z y * (1 - q j n y) ∂ν j z) < ε := by
  have huniform := uniform_integral_unit_tests_of_mass_one hS μ u hu hu0 hmass
    h hh hbound hmono hlim hcont
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp huniform) (ε / 2) (half_pos hε))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (hfixed n)) (ε / 2) (half_pos hε))
  refine ⟨j₀, fun j hj z hz => ?_⟩
  have hi := integrable_density_mul_unit_test (hv j z hz)
    (hq j n).aestronglyMeasurable (Eventually.of_forall (hqbound j n))
  have heq : (∫ y, v j z y * (1 - q j n y) ∂ν j z) =
      (∫ y, v j z y ∂ν j z) - ∫ y, v j z y * q j n y ∂ν j z := by
    rw [← integral_sub (hv j z hz) hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hv0 j z hz] with y hy
    exact mul_nonneg hy (sub_nonneg.mpr (hqbound j n y).2)
  · rw [heq]
    have hfirst := hn₀ n hn z hz
    have hsecond := hj₀ j hj z hz
    rw [Real.dist_eq] at hfirst hsecond
    have ha := (abs_lt.mp hfirst).1
    have hb := (abs_lt.mp hsecond).1
    have hc := (abs_lt.mp hfirst).2
    have hd := (abs_lt.mp hsecond).2
    linarith [hvmass j z hz]
end RicciFlow.Analysis.Integration.Measure
