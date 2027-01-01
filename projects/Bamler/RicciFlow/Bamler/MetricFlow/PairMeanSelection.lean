/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessMean
import RicciFlow.Bamler.MetricFlow.PairCompactnessFullIsometry
import RicciFlow.Analysis.Order.SqrtModulusSelection
/-! # Pointwise mean selection: the first assertion of journal Lemma 7.12 -/
universe u
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- One subsequence of the GIVEN controlled representatives has finite mean limits at
EVERY original time, with the exact upper bound, original modulus and countable discontinuities. -/
theorem exists_subseq_tendsto_mean_of_compactnessBounds
    (hI : OrdConnected I) (hbounded : BddAbove I)
    (P : ℕ → MetricFlowPair.{u} I)
    (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => (P (φ n)).conjugate.meanDistance
        ⟨t,(hP (φ n)).fully t.2⟩) atTop (𝓝 (D t))) ∧
      (∀ t, 0 ≤ D t ∧ D t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
      (∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable := by
  let f (n : ℕ) (t : I) := (P n).conjugate.meanDistance ⟨t,(hP n).fully t.2⟩
  have hfb (t : I) : Bornology.IsBounded (range fun n => f n t) := by
    apply isBounded_iff_bddBelow_bddAbove.mpr
    constructor
    · refine ⟨0,?_⟩
      rintro _ ⟨n,rfl⟩
      exact (P n).conjugate.meanDistance_nonneg _
    · refine ⟨Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t)),?_⟩
      rintro _ ⟨n,rfl⟩
      exact (hP n).meanDistance_le hI hbounded _
  have hmod (n : ℕ) (s t : I) (hst : s ≤ t) :
      f n s ≤ f n t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) := by
    apply (P n).conjugate.meanDistance_le_add (hP n).concentrated
      ⟨s,(hP n).fully s.2⟩ ⟨t,(hP n).fully t.2⟩ hst
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hP n).variance_le hI hbounded _)
  obtain ⟨φ,hφ,D,hlim,hDmod,hcount⟩ :=
    Real.exists_subseq_tendsto_of_sqrt_modulus hI f hfb H.property hmod
  refine ⟨φ,hφ,D,hlim,?_,hDmod,hcount⟩
  intro t
  exact ⟨ge_of_tendsto (hlim t) (Eventually.of_forall (fun n =>
    (P (φ n)).conjugate.meanDistance_nonneg _)),
    le_of_tendsto (hlim t) (Eventually.of_forall (fun n =>
      (hP (φ n)).meanDistance_le hI hbounded _))⟩

/-- Journal Lemma 7.12, first assertion: from actual fully defined representatives of the
controlled quotient class, extract ONE subsequence for the original double integrals at EVERY
time. The actual limit is nonnegative, finite, explicitly bounded and continuous except at
countably many points. No replacement of the given representatives is made. -/
theorem exists_subseq_tendsto_mean_of_mem_compactnessClass
    (hI : OrdConnected I) (hbounded : BddAbove I)
    (P : ℕ → MetricFlowPair.{u} I) (hfull : ∀ n, (P n).IsFullyDefinedOn I)
    (hclass : ∀ n, MetricFlowPairSpace.ofPair (P n) (hfull n) ∈
      MetricFlowPairSpace.compactnessClass I I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => ∫ x, ∫ y, dist x y
        ∂((P (φ n)).conjugate.probability ⟨t,hfull (φ n) t.2⟩ :
          Measure ((P (φ n)).flow.Slice ⟨t,hfull (φ n) t.2⟩))
        ∂((P (φ n)).conjugate.probability ⟨t,hfull (φ n) t.2⟩ :
          Measure ((P (φ n)).flow.Slice ⟨t,hfull (φ n) t.2⟩))) atTop (𝓝 (D t))) ∧
      (∀ t, 0 ≤ D t ∧ D t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
      (∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable := by
  have hP (n : ℕ) : (P n).CompactnessBounds I H V b r :=
    ((P n).compactnessBounds_iff_mem_full_class (hfull n) H V b r).mpr (hclass n)
  obtain ⟨φ,hφ,D,hlim,hDb,hDm,hDc⟩ :=
    exists_subseq_tendsto_mean_of_compactnessBounds hI hbounded P hP
  refine ⟨φ,hφ,D,?_,hDb,hDm,hDc⟩
  intro t
  have heq (n : ℕ) := (P (φ n)).conjugate.meanDistance_eq_integral_integral
    ⟨t,hfull (φ n) t.2⟩
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hP (φ n)).variance_le hI hbounded _))
  simpa only [heq] using hlim t

/-- Journal Lemma 7.12, countability assertion for ANY actual pointwise limit of the
original double integrals. It does not restrict the input to a specially constructed subsequence. -/
theorem countable_not_continuousAt_mean_limit_of_mem_compactnessClass
    (hI : OrdConnected I) (hbounded : BddAbove I)
    (P : ℕ → MetricFlowPair.{u} I) (hfull : ∀ n, (P n).IsFullyDefinedOn I)
    (hclass : ∀ n, MetricFlowPairSpace.ofPair (P n) (hfull n) ∈
      MetricFlowPairSpace.compactnessClass I I H V b r)
    (D : I → ℝ)
    (hlim : ∀ t : I, Tendsto (fun n => ∫ x, ∫ y, dist x y
      ∂((P n).conjugate.probability ⟨t,hfull n t.2⟩ :
        Measure ((P n).flow.Slice ⟨t,hfull n t.2⟩))
      ∂((P n).conjugate.probability ⟨t,hfull n t.2⟩ :
        Measure ((P n).flow.Slice ⟨t,hfull n t.2⟩))) atTop (𝓝 (D t))) :
    {t | ¬ ContinuousAt D t}.Countable := by
  have hP (n : ℕ) : (P n).CompactnessBounds I H V b r :=
    ((P n).compactnessBounds_iff_mem_full_class (hfull n) H V b r).mpr (hclass n)
  have hfin (n : ℕ) (t : I) : (P n).conjugate.variance ⟨t,hfull n t.2⟩ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hP n).variance_le hI hbounded _)
  apply Real.countable_not_continuousAt_of_tendsto_sqrt_modulus
    (fun n t => (P n).conjugate.meanDistance ⟨t,hfull n t.2⟩) D H.property
  · intro n s t hst
    exact (P n).conjugate.meanDistance_le_add (hP n).concentrated _ _ hst (hfin n t)
  · intro t
    simpa only [MetricFlow.ConjugateHeatFlow.meanDistance_eq_integral_integral _ _ (hfin _ _)]
      using hlim t
end Bamler.MetricFlowPair
