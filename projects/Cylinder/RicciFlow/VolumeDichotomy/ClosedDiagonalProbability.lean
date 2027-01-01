/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDiagonalCutoff
import RicciFlow.VolumeDichotomy.ClosedDiagonalTransfer

/-! # A single inner index retaining kernel mass and compact tests

The selected probabilities are literal members of the given inner sequences.
Compact cutoffs retain high mass, bounded continuous tests retain moments and
cutoff errors, and arbitrary eventual geometric conditions are imposed at the
same inner index. No new metric-flow or closed-approximation existence is
asserted by this selection theorem.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy

/-- A cutoff at most one and vanishing off a domain has expectation at most
the probability mass of that domain. -/
theorem kernel_cutoff_integral_le_domain_mass
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) (χ : X →ᵇ ℝ) (K : Set X)
    (hχ : ∀ x, χ x ≤ 1) (hout : ∀ x, x ∉ K → χ x = 0) :
    (∫ x, χ x ∂(μ : Measure X)) ≤ (μ : Measure X).real K := by
  rw [cutoff_heat_integral_eq_compact_integral (μ : Measure X) χ K hout]
  have hi := integral_mono (μ := (μ : Measure X).restrict K)
    (χ.integrable _).integrableOn (integrable_const 1) hχ
  simpa only [integral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] using hi

/-- Choose one actual inner approximation for each outer model, preserving
its high-mass compact cutoff, the first `i+1` compact tests, all eventual
geometric requirements, and any required lower bound for the inner scale.
The cutoffs and tests must already have been fixed before this choice. -/
theorem exists_kernel_mass_and_test_diagonal
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) (ν : ℕ → ℕ → ProbabilityMeasure X)
    (hν : ∀ i, Tendsto (ν i) atTop (𝓝 (μ i)))
    (K : ℕ → Set X) (hK : ∀ i, IsCompact (K i))
    (χ : ℕ → X →ᵇ ℝ) (hχ : ∀ i x, χ i x ≤ 1)
    (hout : ∀ i x, x ∉ K i → χ i x = 0)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i)
    (hmass : ∀ i, 1 - ε i ≤ ∫ x, χ i x ∂(μ i : Measure X))
    (test : ℕ → ℕ → X →ᵇ ℝ) (geometric : ℕ → ℕ → ℕ → Prop)
    (hgeom : ∀ i k, ∀ᶠ j in atTop, geometric i k j) (lower : ℕ → ℕ) :
    ∃ inner : ℕ → ℕ,
      (∀ i, lower i ≤ inner i) ∧
      (∀ i, (ν i (inner i) : Measure X).real (K i)ᶜ < 2 * ε i) ∧
      ∀ i k, k ≤ i → geometric i k (inner i) ∧
        |(∫ x, test i k x ∂(ν i (inner i) : Measure X)) -
          ∫ x, test i k x ∂(μ i : Measure X)| < ε i := by
  have hretained (i : ℕ) : ∀ᶠ j in atTop, (ν i j : Measure X).real (K i)ᶜ < 2 * ε i := by
    have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hν i) (χ i)
    have hlt : 1 - 2 * ε i < ∫ x, χ i x ∂(μ i : Measure X) := by linarith [hmass i, hε i]
    filter_upwards [hm.eventually (Ioi_mem_nhds hlt)] with j hj
    have hle := kernel_cutoff_integral_le_domain_mass (ν i j) (χ i) (K i) (hχ i) (hout i)
    rw [measureReal_compl (hK i).measurableSet, probReal_univ]
    linarith
  have htest (i k : ℕ) : ∀ᶠ j in atTop,
      |(∫ x, test i k x ∂(ν i j : Measure X)) -
        ∫ x, test i k x ∂(μ i : Measure X)| < ε i := by
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hν i) (test i k)
    simpa only [Real.dist_eq] using h.eventually (Metric.ball_mem_nhds _ (hε i))
  obtain ⟨inner, hlower, hinner⟩ := exists_single_inner_diagonal
    (fun i k j => geometric i k j ∧
      |(∫ x, test i k x ∂(ν i j : Measure X)) -
        ∫ x, test i k x ∂(μ i : Measure X)| < ε i ∧
      (ν i j : Measure X).real (K i)ᶜ < 2 * ε i)
    (fun i k => by
      filter_upwards [hgeom i k, htest i k, hretained i] with j hg ht hm
      exact ⟨hg, ht, hm⟩) lower
  exact ⟨inner, hlower, fun i => (hinner i 0 (Nat.zero_le i)).2.2,
    fun i k hk => ⟨(hinner i k hk).1, (hinner i k hk).2.1⟩⟩

end RicciFlow.VolumeDichotomy
