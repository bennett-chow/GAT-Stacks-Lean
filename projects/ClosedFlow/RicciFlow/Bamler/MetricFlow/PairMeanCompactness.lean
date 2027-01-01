/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactMeanDistance
/-! # Full source compact-set assertion of journal Lemma 7.12 -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Bamler.MetricFlowPair
universe u
/-- Journal Lemma7.12 for ANY given pointwise limit of the original double
integrals and the SAME fully defined representatives of the controlled class.
For each compact continuity set and positive epsilon, construct one strict
subsequence with the stated bound for ALL pairs. Together with PairMeanSelection,
this proves all assertions of the journal lemma. -/
theorem exists_subseq_fDistance_le_of_mem_compactnessClass
    {I K : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hfull : ∀ n, (P n).IsFullyDefinedOn I)
    (hclass : ∀ n, MetricFlowPairSpace.ofPair (P n) (hfull n) ∈
      MetricFlowPairSpace.compactnessClass I I H V b r)
    (D : I → ℝ)
    (hlim : ∀ t : I, Tendsto (fun n => ∫ x, ∫ y, dist x y
      ∂((P n).conjugate.probability ⟨t,hfull n t.2⟩ :
        Measure ((P n).flow.Slice ⟨t,hfull n t.2⟩))
      ∂((P n).conjugate.probability ⟨t,hfull n t.2⟩ :
        Measure ((P n).flow.Slice ⟨t,hfull n t.2⟩))) atTop (𝓝 (D t)))
    (hK : IsCompact K) (hKI : K ⊆ I)
    (hD : ContinuousOn D {t : I | (t : ℝ) ∈ K})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ i j,
      fDistance (P (κ i)) (P (κ j)) K ≤
        volume (I \ K) ^ (1 / (2 : ℝ)) + ENNReal.ofReal ε := by
  have hP (n : ℕ) : (P n).CompactnessBounds I H V b r :=
    ((P n).compactnessBounds_iff_mem_full_class (hfull n) H V b r).mpr (hclass n)
  apply exists_subseq_fDistance_le_of_compact_mean_continuity hI hbounded hr hb P hP
    hK hKI D hD _ hε
  intro t
  have heq (n : ℕ) := (P n).conjugate.meanDistance_eq_integral_integral
    ⟨t,hfull n (hKI t.2)⟩
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hP n).variance_le hI hbounded _))
  simpa only [heq] using hlim ⟨t,hKI t.2⟩
end Bamler.MetricFlowPair
