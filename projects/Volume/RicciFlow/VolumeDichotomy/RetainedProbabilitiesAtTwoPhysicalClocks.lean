/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCommonTimeForInnerAndOuterMeasures

/-! # Strict convergence of two prescribed laws on the same row extraction -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal Topology
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Time-wise convergence on the indicated rows in the original embeddings. -/
abbrev ConvergesOnRetainedIndices {I : Option ℕ → Set ℝ} {A : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (rows : ℕ → ℕ) (J : Set ℝ) : Prop :=
  ConvergesWithinOnCompacts (fun o => P (o.map rows)) (C.reindex (Option.map rows)) J

namespace ConvergesOnRetainedIndices
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {α β : ℕ → ℕ}

private theorem flatten
    (h : ConvergesOnRetainedIndices (fun o => P (o.map α)) (C.reindex (Option.map α)) β J) :
    ConvergesOnRetainedIndices P C (α ∘ β) J := by
  let selected (f : Option ℕ → Option ℕ) :=
    ConvergesWithinOnCompacts (fun o => P (f o)) (C.reindex f) J
  have eq : Option.map α ∘ Option.map β = Option.map (α ∘ β) := by funext o; cases o <;> rfl
  exact (congrArg selected eq).mp h

private theorem refine_rows (h : ConvergesOnRetainedIndices P C α J) (strict : StrictMono β) :
    ConvergesOnRetainedIndices P C (α ∘ β) J := flatten (h.comp_strictMono strict)

/-- A single time-wise extraction works outside one null set, starting from the
supplied source indices. The resulting index in the original family is explicit. -/
theorem exists_timewise_refinement (h : ConvergesOnRetainedIndices P C α ∅)
    (ord : (I none).OrdConnected) :
    ∃ β : ℕ → ℕ, StrictMono β ∧ ∃ bad : Set ℝ, volume bad = 0 ∧
      ∀ t ∈ I none \ bad, ConvergesOnRetainedIndices P C (α ∘ β) {t} := by
  obtain ⟨s,mono,U,_,_,_,null,_,_,kept⟩ :=
    ConvergesWithinOnCompacts.exists_subsequence_timewise
      (P := fun o => P (o.map α)) (C := C.reindex (Option.map α)) ord h
  refine ⟨s,mono,⋂ n, U n,null,?_⟩
  intro t ht
  apply flatten
  simpa only [empty_union] using kept t ht

private theorem exists_all_late_offsets {t : ℝ} (s : ℕ → ℕ) (hs : StrictMono s)
    (dom : t ∈ I none) (h : ConvergesOnRetainedIndices P C s {t}) :
    ∃ start : ℕ, ∀ off ≥ start, ∃ B : RetainedSliceProbabilityRows P C t,
      B.row = fun i => s (i + off) := by
  have win : Icc t t ⊆ I none := by simpa only [Icc_self,singleton_subset_iff] using dom
  obtain ⟨m,after⟩ := eventually_atTop.mp (h t t win).2.1
  refine ⟨m,?_⟩
  intro off lo
  let r i := i + off
  have hr : StrictMono r := fun _ _ hlt => Nat.add_lt_add_right hlt off
  let rows := s ∘ r
  have live : ∀ o : Option ℕ, t ∈ C.times (o.map rows) := by
    rintro (_ | n)
    · exact ((after off lo).2 ⟨mem_singleton t, le_rfl, le_rfl⟩).2
    · exact ((after (r n) (lo.trans (Nat.le_add_left off n))).2 ⟨mem_singleton t,le_rfl,le_rfl⟩).1
  have conv := h.refine_rows hr
  exact ⟨⟨rows,hs.comp hr, live, conv,
    conv.strictlyConvergesWithin_probability live (mem_singleton t)⟩, rfl⟩

end ConvergesOnRetainedIndices

/-- Given two converging presentations of the same closed row numbers at different
clocks, choose the time-wise extractions before the two clocks. For every pair of
nonexceptional times the native measures converge along exactly aligned rows.
The original physical row of a based index is specified by `sourceIndex`. -/
theorem exists_aligned_retained_probability_rows_at_two_clocks
    {I K : Option ℕ → Set ℝ} {A D : Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (Q : ∀ o, MetricFlowPair.{u} (K o)) (F : Correspondence.{u, v} (fun o => (Q o).flow) D)
    (first : ConvergesWithinOnCompacts P C ∅) (second : ConvergesWithinOnCompacts Q F ∅)
    (hI : (I none).OrdConnected) (hK : (K none).OrdConnected)
    (sourceIndex : ℕ → ℕ) (strict : StrictMono sourceIndex) :
    ∃ badOld badBased : Set ℝ, volume badOld = 0 ∧ volume badBased = 0 ∧
      ∀ τ ∈ I none \ badOld, ∀ s ∈ K none \ badBased,
        ∃ (old : RetainedSliceProbabilityRows P C τ) (based : RetainedSliceProbabilityRows Q F s),
          old.row = sourceIndex ∘ based.row := by
  have orig : ConvergesOnRetainedIndices P C sourceIndex ∅ := first.comp_strictMono strict
  obtain ⟨a,ha,U,hU,old⟩ := orig.exists_timewise_refinement hI
  have stage : ConvergesOnRetainedIndices Q F a ∅ := second.comp_strictMono ha
  obtain ⟨b,hb,V,hV,formed⟩ := stage.exists_timewise_refinement hK
  refine ⟨U,V,hU,hV,?_⟩
  intro τ hτ s hs
  let r := a ∘ b
  have mono : StrictMono r := ha.comp hb
  have phys : ConvergesOnRetainedIndices P C (sourceIndex ∘ r) {τ} := (old τ hτ).refine_rows hb
  obtain ⟨m,early⟩ := ConvergesOnRetainedIndices.exists_all_late_offsets
    (sourceIndex ∘ r) (strict.comp mono) hτ.1 phys
  obtain ⟨n,late⟩ := ConvergesOnRetainedIndices.exists_all_late_offsets r mono hs.1 (formed s hs)
  obtain ⟨B,hB⟩ := early (max m n) (le_max_left m n)
  obtain ⟨V,hV⟩ := late (max m n) (le_max_right m n)
  exact ⟨B,V,by rw [hB,hV]; rfl⟩

end RicciFlow.VolumeDichotomy
