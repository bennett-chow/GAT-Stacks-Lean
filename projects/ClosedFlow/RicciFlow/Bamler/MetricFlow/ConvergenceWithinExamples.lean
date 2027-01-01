/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.CorrespondenceConstant
import RicciFlow.Bamler.MetricFlow.CollapseExample
/-! # Examples for convergence within a correspondence
Journal Remarks 6.8, 6.11 and 6.14 on actual constant families in their trivial
correspondence. Terminal times of truncations need not converge without a density condition.
On the instantaneous-collapse flow every sequence of points at the final time converges in the
sense of Definition 6.10 to every point there, while strict convergence is ambient convergence.
-/
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Filter
open TopologicalSpace
open scoped ENNReal Topology
universe u
namespace Bamler.MetricFlow
open Correspondence

section Terminal
variable {K : Set ℝ}

/-- Terminal times one unit after a greatest flow time for the sources, and exactly the
greatest time for the limit. -/
def shiftedTerminal (T₀ : ℝ) : Option ℕ → ℝ
  | none => T₀
  | some _ => T₀ + 1

/-- Journal Remark 6.8 needs a density condition: in the trivial correspondence of a flow with
a greatest time, the conjugate heat flows of one point on the truncations before the shifted
terminal times all agree, so they converge uniformly over the whole domain, while the terminal
times do not converge. -/
theorem conjugateFlowConvergesWithin_shiftedTerminal (G : MetricFlow.{u} K) (T₀ : K)
    (hT₀ : ∀ s ∈ K, s ≤ T₀) (x : G.Slice T₀) :
    ConjugateFlowConvergesWithin (constant G (Option ℕ))
        (fun o => K ∩ Iic (shiftedTerminal T₀ o)) (fun _ => inter_subset_left)
        (fun _ => conjugateFlowFrom G T₀ (Measure.dirac x).toProbabilityMeasure
          inter_subset_left fun s hs => hT₀ s hs.1) K ∧
      ¬ Tendsto (fun n => shiftedTerminal T₀ (some n)) atTop (𝓝 (shiftedTerminal T₀ none)) := by
  have hK (o : Option ℕ) : K ∩ Iic (shiftedTerminal T₀ o) = K := by
    refine inter_eq_left.mpr fun s hs => ?_
    cases o with
    | none => exact hT₀ s hs
    | some _ => exact (hT₀ s hs).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨⟨(hK none).symm.subset, Eventually.of_forall fun n => (hK (some n)).symm.subset,
    fun _ => ∅, fun _ => ⟨nullMeasurableSet_empty, empty_subset _⟩,
    Eventually.of_forall fun n => ⟨?_, ?_, ?_⟩, by simp, fun ε _ => ?_⟩, ?_⟩
  · simp only [hK, inter_self, sdiff_empty, subset_rfl]
  · simp only [hK]
  · simp only [hK, inter_self, sdiff_empty, constant_commonTimes, subset_rfl]
  · refine Eventually.of_forall fun n t hn h₀ hc _ => ?_
    exact (wassersteinOnePrimal_self _).le.trans zero_le
  · intro h
    have h₁ : Tendsto (fun _ : ℕ => (T₀ : ℝ) + 1) atTop (𝓝 T₀) := h
    have := tendsto_nhds_unique h₁ tendsto_const_nhds
    linarith
end Terminal

section Collapse

/-- Point masses carried to one ambient point are at zero transport distance. -/
private theorem wassersteinOnePrimal_map_eq_zero_of_dirac {Y₁ Y₂ Z : Type*}
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P₁ : ProbabilityMeasure Y₁) (P₂ : ProbabilityMeasure Y₂) {f₁ : Y₁ → Z} {f₂ : Y₂ → Z}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (y₁ : Y₁) (y₂ : Y₂)
    (h₁ : (P₁ : Measure Y₁) = Measure.dirac y₁) (h₂ : (P₂ : Measure Y₂) = Measure.dirac y₂)
    (h : f₁ y₁ = f₂ y₂) : wassersteinOnePrimal (P₁.map f₁) (P₂.map f₂) = 0 := by
  have e₁ : P₁.map f₁ = (Measure.dirac (f₁ y₁)).toProbabilityMeasure :=
    Subtype.ext (by
      change (P₁ : Measure Y₁).map f₁ = Measure.dirac (f₁ y₁)
      rw [h₁, Measure.map_dirac' hf₁])
  have e₂ : P₂.map f₂ = (Measure.dirac (f₂ y₂)).toProbabilityMeasure :=
    Subtype.ext (by
      change (P₂ : Measure Y₂).map f₂ = Measure.dirac (f₂ y₂)
      rw [h₂, Measure.map_dirac' hf₂])
  rw [e₁, e₂, wassersteinOnePrimal_dirac_dirac_of_borel, h, edist_self]

variable {X : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X]
  [BorelSpace X]

/-- The final time `0` of the past half-line. -/
def finalTime : Iic (0 : ℝ) := ⟨0, mem_Iic.mpr le_rfl⟩

/-- Journal Remarks 6.11 and 6.14, on an actual metric flow (not a metric flow pair): in the
trivial correspondence of the instantaneous-collapse flow over the past half-line, any sequence
of points at the final time converges to any point there within the correspondence, uniformly
over the strict past. The collapse flow carries no full-support conjugate heat flow, so this
illustrates Definition 6.10 for flows; it is not an instance of the pair setting of
Theorem 6.13. -/
theorem collapse_pointConvergesWithin (z : X) (x : Option ℕ → X) :
    (constant (instantCollapse (Iic (0 : ℝ)) X z) (Option ℕ)).PointConvergesWithin
      (fun _ => finalTime) x (Iio 0) := by
  rw [pointConvergesWithin_iff]
  refine ⟨tendsto_const_nhds, fun a b hab => ?_⟩
  refine ⟨fun t ht => hab ht.2, Eventually.of_forall fun n t ht => hab ht.2,
    fun _ => ∅, fun _ => ⟨nullMeasurableSet_empty, empty_subset _⟩,
    Eventually.of_forall fun n => ⟨?_, rfl, ?_⟩, by simp, fun ε _ => ?_⟩
  · intro t ht
    exact ⟨⟨ht.2, ht.2.1, ht.1.2⟩, notMem_empty t⟩
  · intro t ht
    exact ⟨⟨ht.1.2.1, ht.1.2⟩, ⟨ht.1.2.1, ht.1.2⟩⟩
  · refine Eventually.of_forall fun n t hn h₀ hc _ => ?_
    have hne : (⟨t, hn.1⟩ : Iic (0 : ℝ)) ≠ finalTime := fun h =>
      (ne_of_lt hn.2) (congrArg Subtype.val h)
    have hrow (y : X) : collapseKernel (Iic (0 : ℝ)) X z ⟨t, hn.1⟩ finalTime y =
        Measure.dirac z := by
      simp [collapseKernel, hne]
    exact (le_of_eq (wassersteinOnePrimal_map_eq_zero_of_dirac _ _ (measurable_embedding _ _ _)
      (measurable_embedding _ _ _) z z (hrow _) (hrow _) rfl)).trans zero_le

/-- Journal Definition 6.12 on the collapse example: strict convergence at the final time is
exactly convergence of the points. -/
theorem collapse_strictlyConvergesWithin_iff (z : X) (x : Option ℕ → X) :
    (constant (instantCollapse (Iic (0 : ℝ)) X z) (Option ℕ)).StrictlyConvergesWithin
        (T := 0) (fun _ => (mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Iic 0))
        (fun o => (Measure.dirac (x o)).toProbabilityMeasure) ↔
      Tendsto (fun n => x (some n)) atTop (𝓝 (x none)) :=
  strictlyConvergesWithin_dirac_iff (constant (instantCollapse (Iic (0 : ℝ)) X z) (Option ℕ))
    (fun _ => (mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Iic 0)) x

/-- Points alternating between `0` and `1`. -/
def alternating (n : ℕ) : ℝ := if Even n then 0 else 1

theorem not_tendsto_alternating (c : ℝ) : ¬ Tendsto alternating atTop (𝓝 c) := by
  intro h
  have h₂ : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k two_pos) tendsto_id
  have h₃ : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_left k two_pos).trans (Nat.le_succ _))
      tendsto_id
  have e₀ : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 c) := by
    refine (h.comp h₂).congr fun k => ?_
    simp [alternating]
  have e₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 c) := by
    refine (h.comp h₃).congr fun k => ?_
    simp [alternating]
  have := (tendsto_nhds_unique e₀ tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique e₁ tendsto_const_nhds)
  norm_num at this

/-- Journal Remarks 6.11 and 6.14 concretely, on an actual metric flow: the alternating points of
the real collapse flow converge within the trivial correspondence to both `0` and `1`, so the
limits in Definition 6.10 are not unique, while they converge strictly to no point. The collapse
flow carries no metric flow pair (point masses do not have full support on `ℝ`), so this shows
the failure of the converse of Theorem 6.13(b) for flows, not for metric flow pairs. -/
theorem collapse_alternating :
    (∀ c : ℝ, (constant (instantCollapse (Iic (0 : ℝ)) ℝ 0) (Option ℕ)).PointConvergesWithin
      (fun _ => finalTime) (fun o => o.elim c alternating) (Iio 0)) ∧
    ∀ c : ℝ, ¬ (constant (instantCollapse (Iic (0 : ℝ)) ℝ 0) (Option ℕ)).StrictlyConvergesWithin
      (T := 0) (fun _ => (mem_Iic.mpr le_rfl : (0 : ℝ) ∈ Iic 0))
      (fun o => (Measure.dirac (o.elim c alternating)).toProbabilityMeasure) :=
  ⟨fun _ => collapse_pointConvergesWithin 0 _, fun c h =>
    not_tendsto_alternating c ((collapse_strictlyConvergesWithin_iff 0 _).mp h)⟩
end Collapse
end Bamler.MetricFlow
