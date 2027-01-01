/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceComparison
/-! # Discarding null time sets from actual comparisons -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J N : Set ℝ} {r : ℝ}
/-- Discard an additional null subset of the ambient time set that avoids J,
retaining the same radius and the original coupling at each remaining time. -/
def AdmissibleComparison.discardNullTimes (B : C.AdmissibleComparison i j μ ν J r)
    (hN : volume N = 0) (hNA : N ⊆ A) (hJN : Disjoint J N) :
    C.AdmissibleComparison i j μ ν J r where
  positive := B.positive
  exceptional := B.exceptional ∪ N
  measurable_exceptional := B.measurable_exceptional.union (NullMeasurableSet.of_null hN)
  exceptional_subset := union_subset B.exceptional_subset hNA
  retained t ht := ⟨(B.retained ht).1, fun h => h.elim (B.retained ht).2
    (fun hn => Set.disjoint_left.mp hJN ht hn)⟩
  defined t ht := B.defined ⟨ht.1, fun h => ht.2 (Or.inl h)⟩
  coupling t := B.coupling ⟨t, t.2.1, fun h => t.2.2 (Or.inl h)⟩
  isCoupling t := B.isCoupling ⟨t, t.2.1, fun h => t.2.2 (Or.inl h)⟩
  volume_le := (measure_union_le _ _).trans (by simpa only [hN, add_zero] using B.volume_le)
  kernel_cost_le s t hst := B.kernel_cost_le
    ⟨s, s.2.1, fun h => s.2.2 (Or.inl h)⟩ ⟨t, t.2.1, fun h => t.2.2 (Or.inl h)⟩ hst
/-- The new exceptional set is exactly the union with the given null set. -/
@[simp] theorem AdmissibleComparison.discardNullTimes_exceptional
    (B : C.AdmissibleComparison i j μ ν J r) (hN : volume N = 0)
    (hNA : N ⊆ A) (hJN : Disjoint J N) :
    (B.discardNullTimes hN hNA hJN).exceptional = B.exceptional ∪ N := rfl
/-- Every remaining coupling is exactly the original coupling at that time. -/
@[simp] theorem AdmissibleComparison.discardNullTimes_coupling
    (B : C.AdmissibleComparison i j μ ν J r) (hN : volume N = 0)
    (hNA : N ⊆ A) (hJN : Disjoint J N) (t : (A \ (B.exceptional ∪ N) : Set ℝ)) :
    (B.discardNullTimes hN hNA hJN).coupling t =
      B.coupling ⟨t, t.2.1, fun h => t.2.2 (Or.inl h)⟩ := rfl
end Bamler.MetricFlow.Correspondence
