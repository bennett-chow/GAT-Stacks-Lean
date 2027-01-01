/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
/-! # Exact diagonal comparisons on conull embedding domains
The exceptional set is precisely the missing time set, which is Lebesgue
measurable without requiring a Borel hull or deleting any designated time.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {A : Set ℝ}
/-- Construct the actual diagonal coupling family at every embedded time,
excluding exactly the missing ambient times. All ordered kernel costs vanish. -/
def AdmissibleComparison.diagonal (C : Correspondence.{u, v} F A) (i : ι)
    (μ : (F i).ConjugateHeatFlow) {J : Set ℝ} (hJ : J ⊆ C.times i)
    (hnull : volume (A \ C.times i) = 0) {r : ℝ} (hr : 0 < r) :
    C.AdmissibleComparison i i μ μ J r := by
  have hd : A \ (A \ C.times i) ⊆ C.commonTimes i i := by
    intro t ht
    have hi : t ∈ C.times i := by by_contra h; exact ht.2 ⟨ht.1, h⟩
    exact ⟨hi, hi⟩
  refine {
    positive := hr
    exceptional := A \ C.times i
    measurable_exceptional := NullMeasurableSet.of_null hnull
    exceptional_subset := sdiff_subset
    retained := fun t ht => ⟨C.subset_ambient i (hJ ht), fun h => h.2 (hJ ht)⟩
    defined := hd
    coupling := fun t =>
      (μ.probability (C.leftTime i i ⟨t, hd t.2⟩) : Measure _).map (fun x => (x, x))
    isCoupling := by
      intro t
      let ρ := μ.probability (C.leftTime i i ⟨t, hd t.2⟩)
      change ((ρ : Measure ((F i).Slice (C.leftTime i i ⟨t, hd t.2⟩))).map
        (fun x => (x, x))).IsCoupling
          (ρ : Measure ((F i).Slice (C.leftTime i i ⟨t, hd t.2⟩)))
          (ρ : Measure ((F i).Slice (C.leftTime i i ⟨t, hd t.2⟩)))
      exact Measure.isCoupling_diagonal
        (ρ : Measure ((F i).Slice (C.leftTime i i ⟨t, hd t.2⟩)))
    volume_le := hnull.trans_le bot_le
    kernel_cost_le := ?_ }
  intro s t hst
  let s' : C.commonTimes i i := ⟨s, hd s.2⟩
  let t' : C.commonTimes i i := ⟨t, hd t.2⟩
  calc
    _ = ∫⁻ x, C.kernelTransportCost i i s' t' hst (x, x)
        ∂(μ.probability (C.leftTime i i t') : Measure ((F i).Slice (C.leftTime i i t'))) :=
      lintegral_map (C.measurable_kernelTransportCost i i s' t' hst)
        (measurable_id.prodMk measurable_id)
    _ = ∫⁻ _x, (0 : ℝ≥0∞)
        ∂(μ.probability (C.leftTime i i t') : Measure ((F i).Slice (C.leftTime i i t'))) :=
      lintegral_congr (fun x => C.kernelTransportCost_diagonal i s' t' hst x)
    _ = 0 := lintegral_zero
    _ ≤ _ := bot_le

/-- The diagonal comparison discards exactly the missing embedding times. -/
@[simp] theorem AdmissibleComparison.diagonal_exceptional
    (C : Correspondence.{u, v} F A) (i : ι) (μ : (F i).ConjugateHeatFlow)
    {J : Set ℝ} (hJ : J ⊆ C.times i) (hnull : volume (A \ C.times i) = 0)
    {r : ℝ} (hr : 0 < r) :
    (AdmissibleComparison.diagonal C i μ hJ hnull hr).exceptional = A \ C.times i := rfl
/-- A flow has zero distance to itself in a correspondence defined conull in the
ambient, provided all designated times have embeddings. -/
theorem fDistanceWithin_self_of_null_compl (C : Correspondence.{u, v} F A) (i : ι)
    (μ : (F i).ConjugateHeatFlow) {J : Set ℝ} (hJ : J ⊆ C.times i)
    (hnull : volume (A \ C.times i) = 0) : C.fDistanceWithin i i μ μ J = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have h := fDistanceWithin_le_of_comparison
    (AdmissibleComparison.diagonal C i μ hJ hnull (show (0 : ℝ) < ε from hε))
  simpa using h
end Bamler.MetricFlow.Correspondence
