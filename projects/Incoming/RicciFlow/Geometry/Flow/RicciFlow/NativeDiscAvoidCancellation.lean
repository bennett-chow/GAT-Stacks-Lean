/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Real.Cardinality
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscIsoCompact

/-! # Avoiding cancellation of section values almost everywhere -/
noncomputable section
open Set Filter MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The chosen representatives may use arbitrary pointwise charts.
Only the zero sets of the linear combinations must be measurable. -/
def nativeDiscAvoidCancellationContract : Prop :=
  ∀ {X ι : Type*} [MeasurableSpace X] [Fintype ι] (μ : Measure X) [SFinite μ]
    (z : X → ι → ℂ), (∀ x, ∃ i, z x i ≠ 0) →
    (∀ a : ι → ℝ, MeasurableSet {x | ∑ i, (a i : ℂ) * z x i = 0}) →
    ∃ a : ι → ℝ, ∀ᵐ x ∂μ, ∑ i, (a i : ℂ) * z x i ≠ 0

private lemma cancel_pair {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f g : X → ℂ) (hg : MeasurableSet {x | g x = 0})
    (hf : ∀ t : ℝ, MeasurableSet {x | f x + (t : ℂ) * g x = 0}) :
    ∃ t : ℝ, ∀ᵐ x ∂μ, f x + (t : ℂ) * g x = 0 → f x = 0 ∧ g x = 0 := by
  let S := fun t : ℝ => {x | f x + (t : ℂ) * g x = 0} \ {x | g x = 0}
  have hm (t) : MeasurableSet (S t) := (hf t).diff hg
  have hd : Pairwise (fun s t => Disjoint (S s) (S t)) := by
    intro s t hst
    apply disjoint_left.mpr
    intro x hx hy
    have h : (s : ℂ) * g x = (t : ℂ) * g x := add_left_cancel (hx.1.trans hy.1.symm)
    exact hst (Complex.ofReal_injective (mul_right_cancel₀ (show g x ≠ 0 from hx.2) h))
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hm hd
  obtain ⟨t, ht⟩ : ∃ t, μ (S t) = 0 := by
    by_contra! h
    exact not_countable_univ (hc.mono fun t _ => (h t).bot_lt)
  refine ⟨t, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp ht] with x hx he
  have hz : g x = 0 := Classical.byContradiction fun h => hx ⟨he, h⟩
  exact ⟨by simpa only [hz, mul_zero, add_zero] using he, hz⟩

/-- At each insertion discard the null set where the new
pair cancels. No measurable choice of frames is needed. -/
theorem native_disc_avoid_cancellation : nativeDiscAvoidCancellationContract := by
  classical
  intro X ι _ _ μ _ z hn hm
  let F := fun (a : ι → ℝ) x => ∑ i, (a i : ℂ) * z x i
  have h (s : Finset ι) : ∃ a, ∀ᵐ x ∂μ, F a x = 0 → ∀ i ∈ s, z x i = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Eventually.of_forall fun x _ i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha⟩ := ih
      let b := fun (t : ℝ) (j : ι) => a j + if i = j then t else 0
      have he (t) (x) : F (b t) x = F a x + (t : ℂ) * z x i := by
        simp [F, b, add_mul, Finset.sum_add_distrib, apply_ite Complex.ofReal, ite_mul]
      have hg : MeasurableSet {x | z x i = 0} := by
        simpa [apply_ite Complex.ofReal, ite_mul] using hm (fun j => if i = j then 1 else 0)
      have hf (t : ℝ) : MeasurableSet {x | F a x + (t : ℂ) * z x i = 0} := by
        simp_rw [← he t]
        exact hm _
      obtain ⟨t, ht⟩ := cancel_pair μ (F a) (fun x => z x i) hg hf
      refine ⟨b t, ?_⟩
      filter_upwards [ha, ht] with x hx hxt hz j hj
      obtain ⟨h₁, h₂⟩ := hxt ((he t x).symm.trans hz)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h₂
      exact hx h₁ j hj
  obtain ⟨a, ha⟩ := h Finset.univ
  refine ⟨a, ?_⟩
  filter_upwards [ha] with x hx he
  obtain ⟨i, hi⟩ := hn x
  exact hi (hx he i (Finset.mem_univ i))

end DifferentialGeometry.PDE.RicciFlow
end
