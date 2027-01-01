/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Correspondence
import Mathlib.MeasureTheory.Measure.DiracProba
/-! # Equal-time identity for actual limiting kernels -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- Actual weak limits of old equal-time rows are the identity kernel.
A measurable embedding of the limit carrier into the original ambient reflects
the Dirac identity; no metric structure on that carrier is needed. -/
theorem kernel_eq_id_of_equal_time_limits
    (C : Correspondence.{u, v} F A) (t : A) (ht : ∀ n, (t : ℝ) ∈ C.times n)
    {Y : Type w} [MeasurableSpace Y] (j : Y → C.Space t) (hj : MeasurableEmbedding j)
    (κ : Kernel Y Y) [IsMarkovKernel κ]
    (ha : ∀ y, ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
      Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => ((F n).kernelProbability
        ⟨t, C.subset_domain n (ht n)⟩ ⟨t, C.subset_domain n (ht n)⟩ le_rfl (xn n)).map
          (C.embedding n ⟨t, ht n⟩)) atTop (𝓝 ((κ y).toProbabilityMeasure.map j))) :
    κ = Kernel.id := by
  ext1 y
  obtain ⟨xn, hxn, hκ⟩ := ha y
  have he (n : ℕ) : ((F n).kernelProbability
      ⟨t, C.subset_domain n (ht n)⟩ ⟨t, C.subset_domain n (ht n)⟩ le_rfl (xn n)).map
        (C.embedding n ⟨t, ht n⟩) = diracProba (C.embedding n ⟨t, ht n⟩ (xn n)) := by
    apply Subtype.ext
    change ((F n).kernel _ _ le_rfl (xn n)).map _ = _
    rw [(F n).kernel_refl, Kernel.id_apply]
    exact Measure.map_dirac' (C.measurable_embedding n ⟨t, ht n⟩) _
  have hD := continuous_diracProba.continuousAt.tendsto.comp hxn
  have hprob : (κ y).toProbabilityMeasure.map j = diracProba (j y) :=
    tendsto_nhds_unique (hκ.congr he) hD
  apply hj.map_injective
  have hm : (κ y).map j = Measure.dirac (j y) :=
    congrArg (fun p : ProbabilityMeasure (C.Space t) => (p : Measure (C.Space t))) hprob
  exact hm.trans (Measure.map_dirac' hj.measurable y).symm
end Bamler.MetricFlow.Correspondence
