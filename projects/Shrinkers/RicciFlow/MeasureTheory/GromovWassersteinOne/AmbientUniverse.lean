/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientReduction
import Mathlib.Logic.Small.Set
/-! # Common ambient reduction across universes
The union of two embedded source carriers is small in their shared universe.
Transporting its complete separable metric structure to a small carrier gives
an actual common embedding with the same point maps and transport costs.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal
universe u v
namespace Metric.CommonEmbedding
/-- Any two complete separable spaces embedded in a metric ambient have a common
embedding in their source universe, with an actual isometry back into the given
ambient commuting with both source maps. The ambient universe may differ. -/
theorem exists_isometric_model_of_isometries
    {X Y : Type u} {Z : Type v} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    ∃ (e : CommonEmbedding X Y) (k : e.Space → Z),
      Isometry k ∧ k ∘ e.left = i ∧ k ∘ e.right = j := by
  let S : Set Z := range i ∪ range j
  have hSc : IsComplete S :=
    hi.isUniformInducing.isComplete_range.union hj.isUniformInducing.isComplete_range
  have hSs : IsSeparable S := (isSeparable_range hi.continuous).union
    (isSeparable_range hj.continuous)
  let : CompleteSpace S := hSc.completeSpace_coe
  let : SeparableSpace S := hSs.separableSpace
  let : Small.{u} S := inferInstanceAs (Small.{u} ↥(range i ∪ range j))
  let T := Shrink.{u} S
  let e : T ≃ S := (equivShrink S).symm
  let : MetricSpace T := MetricSpace.induced e e.injective inferInstance
  let f : T ≃ᵢ S := { e with isometry_toFun := fun _ _ => rfl }
  let : CompleteSpace T := f.completeSpace_iff.mpr inferInstance
  let : SeparableSpace T := f.isometry.isEmbedding.separableSpace
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let a : X → T := fun x => f.symm ⟨i x, Or.inl (mem_range_self x)⟩
  let b : Y → T := fun y => f.symm ⟨j y, Or.inr (mem_range_self y)⟩
  have ha : Isometry a := f.symm.isometry.comp (fun x y => hi x y)
  have hb : Isometry b := f.symm.isometry.comp (fun x y => hj x y)
  let q : CommonEmbedding X Y :=
    ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a, b, ha, hb⟩
  refine ⟨q, fun t => (f t : Z), isometry_subtype_coe.comp f.isometry, ?_, ?_⟩
  · funext x
    exact congrArg Subtype.val (f.apply_symm_apply _)
  · funext y
    exact congrArg Subtype.val (f.apply_symm_apply _)
end Metric.CommonEmbedding

namespace Metric.CommonEmbedding
/-- An ambient in any universe gives exactly the same transport cost in a common
complete separable ambient in the shared source universe. -/
theorem exists_cost_eq_of_isometries_any_universe
    {X Y : Type u} {Z : Type v} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    ∃ e : CommonEmbedding X Y, e.cost μ ν = wassersteinOnePrimal (μ.map i) (ν.map j) := by
  obtain ⟨e, k, hk, hki, hkj⟩ := exists_isometric_model_of_isometries hi hj
  refine ⟨e, ?_⟩
  have h := wassersteinOnePrimal_map_eq_of_complete_source (μ.map e.left) (ν.map e.right) hk
  rw [ProbabilityMeasure.map_map μ hk.continuous.measurable e.isometry_left.continuous.measurable,
    ProbabilityMeasure.map_map ν hk.continuous.measurable e.isometry_right.continuous.measurable,
    hki, hkj] at h
  exact h.symm
end Metric.CommonEmbedding
namespace MeasureTheory.ProbabilityMeasure
/-- Every actual common isometric ambient bounds Gromov--Wasserstein distance,
regardless of the ambient carrier universe, completeness or separability. -/
theorem gromovWassersteinOne_le_of_isometries_any_universe
    {X Y : Type u} {Z : Type v} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    gromovWassersteinOne μ ν ≤ wassersteinOnePrimal (μ.map i) (ν.map j) := by
  obtain ⟨e, he⟩ := Metric.CommonEmbedding.exists_cost_eq_of_isometries_any_universe μ ν hi hj
  exact (gromovWassersteinOne_le_cost μ ν e).trans_eq he
end MeasureTheory.ProbabilityMeasure
