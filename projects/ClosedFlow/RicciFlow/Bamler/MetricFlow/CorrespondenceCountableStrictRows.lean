/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelCompactness
import RicciFlow.MeasureTheory.Measure.CountableTightSubsequence
import RicciFlow.Topology.MetricSpace.VaryingDenseCauchy
import RicciFlow.MeasureTheory.WassersteinOne.Space
/-! # One subsequence for every supported backward row -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- One actual subsequence makes backward rows Cauchy for EVERY supported terminal
point and EVERY point approximation, simultaneously for a countable family of strict
ordered time pairs. Only weak distinguished slice convergence and a common H are input. -/
theorem exists_subseq_cauchy_rows_countable
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {ι : Type w} [Countable ι] (s t : ι → A)
    [∀ k, CompleteSpace (C.Space (s k))] [∀ k, SeparableSpace (C.Space (s k))]
    [∀ k, SeparableSpace (C.Space (t k))]
    (hs : ∀ k n, (s k : ℝ) ∈ C.times n) (ht : ∀ k n, (t k : ℝ) ∈ C.times n)
    (hst : ∀ k, s k < t k) {H : NNReal} (hH : ∀ n, (F n).IsHConcentrated H)
    (ρs : ∀ k, ProbabilityMeasure (C.Space (s k)))
    (ρt : ∀ k, ProbabilityMeasure (C.Space (t k)))
    (hρs : ∀ k, Tendsto (fun n => ((μ n).probability ⟨s k, C.subset_domain n (hs k n)⟩).map
      (C.embedding n ⟨s k, hs k n⟩)) atTop (𝓝 (ρs k)))
    (hρt : ∀ k, Tendsto (fun n => ((μ n).probability ⟨t k, C.subset_domain n (ht k n)⟩).map
      (C.embedding n ⟨t k, ht k n⟩)) atTop (𝓝 (ρt k))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ k (x : (ρt k : Measure (C.Space (t k))).support)
      (yn : ∀ n, (F (κ n)).Slice ⟨t k, C.subset_domain (κ n) (ht k (κ n))⟩),
      Tendsto (fun n => C.embedding (κ n) ⟨t k, ht k (κ n)⟩ (yn n))
        atTop (𝓝 (x : C.Space (t k))) →
      CauchySeq (fun n => WassersteinOne.ofProbabilityMeasure (X := C.Space (s k))
        (((F (κ n)).kernelProbability ⟨s k, C.subset_domain (κ n) (hs k (κ n))⟩
          ⟨t k, C.subset_domain (κ n) (ht k (κ n))⟩ (hst k).le (yn n)).map
            (C.embedding (κ n) ⟨s k, hs k (κ n)⟩))) := by
  let S (k : ι) := (ρt k : Measure (C.Space (t k))).support
  let (k : ι) : Nonempty (S k) := (ρt k).onSupport.nonempty
  let d (k : ι) := denseSeq (S k)
  have ha (k : ι) (j : ℕ) : ∃ xn : ∀ n, (F n).Slice ⟨t k, C.subset_domain n (ht k n)⟩,
      Tendsto (fun n => C.embedding n ⟨t k, ht k n⟩ (xn n))
        atTop (𝓝 ((d k j : S k) : C.Space (t k))) :=
    exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ n).probability ⟨t k, C.subset_domain n (ht k n)⟩)
      (fun n => C.embedding n ⟨t k, ht k n⟩) (fun n => C.measurable_embedding n _)
      (hρt k) (d k j).2
  choose xn hxn using ha
  let q (n : ℕ) (p : ι × ℕ) : ProbabilityMeasure (C.Space (s p.1)) := ((F n).kernelProbability
    ⟨s p.1, C.subset_domain n (hs p.1 n)⟩
    ⟨t p.1, C.subset_domain n (ht p.1 n)⟩ (hst p.1).le (xn p.1 p.2 n)).map
      (C.embedding n ⟨s p.1, hs p.1 n⟩)
  have hT (p : ι × ℕ) : IsTightMeasureSet (range fun n => (q n p : Measure (C.Space (s p.1)))) :=
    isTightMeasureSet_mapped_kernel_rows (Z := C.Space (s p.1)) (W := C.Space (t p.1))
      F μ (hst p.1) (fun n => C.subset_domain n (hs p.1 n))
      (fun n => C.subset_domain n (ht p.1 n))
      (fun n => C.embedding n ⟨s p.1, hs p.1 n⟩) (fun n => C.isometry_embedding n _)
      (fun n => C.embedding n ⟨t p.1, ht p.1 n⟩) (fun n => C.isometry_embedding n _)
      (hρs p.1) (hρt p.1) (xn p.1 p.2) (hxn p.1 p.2)
  obtain ⟨κ, hκ, σ, hσ⟩ := exists_subseq_tendsto_countable_of_isTightMeasureSet q hT
  have hW (p : ι × ℕ) : Tendsto (fun n =>
      WassersteinOne.ofProbabilityMeasure (X := C.Space (s p.1)) (q (κ n) p))
      atTop (𝓝 (WassersteinOne.ofProbabilityMeasure (σ p))) := by
    let B : NNReal := ⟨(H : ℝ) * ((t p.1 : ℝ) - s p.1),
      mul_nonneg H.property (sub_nonneg.mpr (hst p.1).le)⟩
    apply tendsto_iff_edist_tendsto_0.mpr
    apply tendsto_wassersteinOnePrimal_of_tendsto_of_bounded_metricVariance (hσ p)
      (C := B)
    apply Eventually.of_forall
    intro n
    dsimp [q]
    rw [metricVariance_map_isometry _ _ (C.isometry_embedding (κ n) _)]
    have hB : ENNReal.ofReal ((H : ℝ) * ((t p.1 : ℝ) - s p.1)) = (B : ℝ≥0∞) := by
      change ENNReal.ofReal (B : ℝ) = (B : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [← hB]
    have hb := hH (κ n) ⟨s p.1, C.subset_domain (κ n) (hs p.1 (κ n))⟩
      ⟨t p.1, C.subset_domain (κ n) (ht p.1 (κ n))⟩ (hst p.1).le
      (xn p.1 p.2 (κ n)) (xn p.1 p.2 (κ n))
    simpa only [kernelProbability, Measure.coe_toProbabilityMeasure, edist_self,
      zero_pow (by decide : 2 ≠ 0), zero_add] using hb
  refine ⟨κ, hκ, ?_⟩
  intro k x yn hyn
  let e := fun n => C.embedding (κ n) ⟨t k, ht k (κ n)⟩
  let f := fun n y => WassersteinOne.ofProbabilityMeasure (X := C.Space (s k))
    (((F (κ n)).kernelProbability ⟨s k, C.subset_domain (κ n) (hs k (κ n))⟩
      ⟨t k, C.subset_domain (κ n) (ht k (κ n))⟩ (hst k).le y).map
        (C.embedding (κ n) ⟨s k, hs k (κ n)⟩))
  apply Metric.cauchySeq_of_dense_varying_approximations e
    (fun n => C.isometry_embedding (κ n) _) f ?_
    (D := range fun j => ((d k j : S k) : C.Space (t k))) ?_ ?_ yn hyn
  · intro n a b
    change wassersteinOnePrimal
      (((F (κ n)).kernelProbability _ _ (hst k).le a).map
        (C.embedding (κ n) ⟨s k, hs k (κ n)⟩))
      (((F (κ n)).kernelProbability _ _ (hst k).le b).map
        (C.embedding (κ n) ⟨s k, hs k (κ n)⟩)) ≤ (1 : ℝ≥0∞) * edist a b
    rw [one_mul]
    exact (wassersteinOnePrimal_map_eq_of_complete_source _ _
      (C.isometry_embedding (κ n) _)).trans_le
      ((F (κ n)).wassersteinOnePrimal_kernel_le_edist _ _ _ _ _)
  · rintro z ⟨j, rfl⟩
    exact ⟨(fun n => xn k j (κ n)), (hxn k j).comp hκ.tendsto_atTop, (hW (k,j)).cauchySeq⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨j, hj⟩ := (denseRange_denseSeq (S k)).exists_dist_lt x hε
    exact ⟨d k j, mem_range_self j, hj⟩
end Bamler.MetricFlow.Correspondence
