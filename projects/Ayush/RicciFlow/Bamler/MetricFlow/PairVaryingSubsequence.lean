/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairVaryingIncreasingLimit
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
/-!
# Subsequences of the sources of a varying family

For a varying family `varyingFamily P Q` (original pairs `P n` over intervals `I n`, limit `Q`)
and a correspondence `C` of it, `varyingReindex C ψ` is the correspondence of the subsequence
`varyingFamily (I := I ∘ ψ) (fun n => P (ψ n)) Q`, with the same limit. Its slot `some n` is the
slot `some (ψ n)` of `C`; the ambient slices, the limit slot and every embedding are those of `C`.

The generic `MetricFlow.Correspondence.reindex C (Option.map ψ)` does not have this type: the
reindexed family `fun o => varyingFamily P Q (o.map ψ)` is not definitionally the varying family
of the subsequence for a variable index (its ambient intervals are `(o.map ψ).elim L I`, not
`o.elim L (I ∘ ψ)`).

* `fDistanceWithin_restrictTime_varyingReindex`: in every time restriction, the within-distance of
  the slots `some n` and `none` of `varyingReindex C ψ` equals that of the slots `some (ψ n)` and
  `none` of `C` (as `MetricFlow.Correspondence.fDistanceWithin_reindex` for `reindex`).
* `ConvergesWithinOnCompacts.varyingSubsequence`: convergence on compact time-intervals retaining
  any `J` passes to every subsequence `ψ` with `ψ → ∞`, to the same limit, in `varyingReindex C ψ`.
-/
open Set Filter
open scoped Topology
namespace Bamler.MetricFlowPair
open MetricFlow
universe u v

variable {I : ℕ → Set ℝ} {L A J : Set ℝ} {P : ∀ n, MetricFlowPair.{u} (I n)}
  {Q : MetricFlowPair.{u} L}

/-- The correspondence of a subsequence of the sources of a varying family, with the same limit.
The slot `some n` is the slot `some (ψ n)` of `C`, and the limit slot is unchanged; the ambient
slices and every embedding are those of `C`. -/
def varyingReindex (C : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (ψ : ℕ → ℕ) :
    MetricFlow.Correspondence.{u, v}
      (fun o => (varyingFamily (I := I ∘ ψ) (fun n => P (ψ n)) Q o).flow) A where
  Space := C.Space
  metric := C.metric
  times
    | some n => C.times (some (ψ n))
    | none => C.times none
  subset_domain
    | some n => C.subset_domain (some (ψ n))
    | none => C.subset_domain none
  subset_ambient
    | some n => C.subset_ambient (some (ψ n))
    | none => C.subset_ambient none
  embedding
    | some n => C.embedding (some (ψ n))
    | none => C.embedding none
  isometry_embedding
    | some n => C.isometry_embedding (some (ψ n))
    | none => C.isometry_embedding none

/-- The source slots of the reindexed correspondence are the selected source slots. -/
@[simp] theorem varyingReindex_times_some
    (C : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (ψ : ℕ → ℕ) (n : ℕ) : (varyingReindex C ψ).times (some n) = C.times (some (ψ n)) := rfl

/-- The limit slot of the reindexed correspondence is unchanged. -/
@[simp] theorem varyingReindex_times_none
    (C : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (ψ : ℕ → ℕ) : (varyingReindex C ψ).times none = C.times none := rfl

/-- Each source embedding of the reindexed correspondence is the selected source embedding. -/
@[simp] theorem varyingReindex_embedding_some
    (C : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (ψ : ℕ → ℕ) (n : ℕ) (t : C.times (some (ψ n))) :
    (varyingReindex C ψ).embedding (some n) t = C.embedding (some (ψ n)) t := rfl

/-- The limit embedding of the reindexed correspondence is unchanged. -/
@[simp] theorem varyingReindex_embedding_none
    (C : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (ψ : ℕ → ℕ) (t : C.times none) :
    (varyingReindex C ψ).embedding none t = C.embedding none t := rfl

/-- In every time restriction, the within-distance of the slots `some n` and `none` of the
reindexed correspondence equals that of the slots `some (ψ n)` and `none` of `C`: the comparisons
of the two are the same data. This is the analogue of
`MetricFlow.Correspondence.fDistanceWithin_reindex`. -/
theorem fDistanceWithin_restrictTime_varyingReindex
    (C : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (ψ : ℕ → ℕ) (n : ℕ) {B K : Set ℝ} (hB : B ⊆ A) :
    ((varyingReindex C ψ).restrictTime hB).fDistanceWithin (some n) none
        (P (ψ n)).conjugate Q.conjugate K =
      (C.restrictTime hB).fDistanceWithin (some (ψ n)) none (P (ψ n)).conjugate
        Q.conjugate K := by
  apply le_antisymm
  · refine MetricFlow.Correspondence.le_fDistanceWithin fun r B₀ => ?_
    exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
      (⟨B₀.positive, B₀.exceptional, B₀.measurable_exceptional, B₀.exceptional_subset,
        B₀.retained, B₀.defined, B₀.coupling, B₀.isCoupling, B₀.volume_le, B₀.kernel_cost_le⟩ :
        ((varyingReindex C ψ).restrictTime hB).AdmissibleComparison (some n) none
          (P (ψ n)).conjugate Q.conjugate K r)
  · refine MetricFlow.Correspondence.le_fDistanceWithin fun r B₀ => ?_
    exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
      (⟨B₀.positive, B₀.exceptional, B₀.measurable_exceptional, B₀.exceptional_subset,
        B₀.retained, B₀.defined, B₀.coupling, B₀.isCoupling, B₀.volume_le, B₀.kernel_cost_le⟩ :
        (C.restrictTime hB).AdmissibleComparison (some (ψ n)) none
          (P (ψ n)).conjugate Q.conjugate K r)

/-- **Convergence passes to subsequences of the sources.** Convergence on compact time-intervals of
a varying family retaining `J` gives the same convergence, retaining `J`, of every subsequence of
its sources to the same limit, in the reindexed correspondence. -/
theorem ConvergesWithinOnCompacts.varyingSubsequence
    {C : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A}
    (h : ConvergesWithinOnCompacts (varyingFamily P Q) C J) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) :
    ConvergesWithinOnCompacts (varyingFamily (I := I ∘ ψ) (fun n => P (ψ n)) Q)
      (varyingReindex C ψ) J := by
  intro a c hac
  obtain ⟨hnull, hev, hlim⟩ := h a c hac
  exact ⟨hnull, hψ.eventually hev, (hlim.comp hψ).congr fun n =>
    (fDistanceWithin_restrictTime_varyingReindex C ψ n inter_subset_left).symm⟩

end Bamler.MetricFlowPair
