/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WindowTowerKernels
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # The metric flow on the union of compatible measured windows -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Bamler.MetricFlow.MeasuredWindowTower
universe u
variable (T : MeasuredWindowTower.{u})

private def push (s : T.domain) {n : ℕ} (hs : s.val ∈ T.times n) :
    Kernel (T.Fiber s) ((T.flow n).Slice ⟨s, hs⟩) :=
  Kernel.deterministic (T.identify s hs) (T.identify s hs).continuous.measurable

private theorem square (s t : T.domain) (hst : s ≤ t) {n : ℕ}
    (hs : s.val ∈ T.times n) (ht : t.val ∈ T.times n) :
    T.push s hs ∘ₖ T.kernel s t hst =
      (T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst ∘ₖ T.push t ht := by
  rw [push, push, Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap]
  apply Kernel.ext
  intro x
  exact (Kernel.map_apply _ (T.identify s hs).continuous.measurable x).trans
    (T.map_kernel s t hst hs ht x)

private theorem push_cancel (s : T.domain) {n : ℕ} (hs : s.val ∈ T.times n)
    {X : Type u} [MeasurableSpace X] {κ η : Kernel X (T.Fiber s)}
    (h : T.push s hs ∘ₖ κ = T.push s hs ∘ₖ η) : κ = η := by
  rw [push, Kernel.deterministic_comp_eq_map, Kernel.deterministic_comp_eq_map] at h
  apply Kernel.ext
  intro x
  apply (T.identify s hs).toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_injective
  exact ((Kernel.map_apply κ (T.identify s hs).continuous.measurable x).symm.trans
    (congrArg (fun k : Kernel X ((T.flow n).Slice _) => k x) h)).trans
    (Kernel.map_apply η (T.identify s hs).continuous.measurable x)

private theorem global_refl (t : T.domain) : T.kernel t t le_rfl = Kernel.id := by
  apply T.push_cancel t (T.mem_first t)
  rw [T.square t t le_rfl (T.mem_first t) (T.mem_first t), (T.flow _).kernel_refl,
    Kernel.id_comp, Kernel.comp_id]

private theorem global_comp (r s t : T.domain) (hrs : r ≤ s) (hst : s ≤ t) :
    T.kernel r s hrs ∘ₖ T.kernel s t hst = T.kernel r t (hrs.trans hst) := by
  let n := max (max (T.first r) (T.first s)) (T.first t)
  have hr : r.val ∈ T.times n :=
    T.increasing ((le_max_left _ _).trans (le_max_left _ _)) (T.mem_first r)
  have hs : s.val ∈ T.times n :=
    T.increasing ((le_max_right _ _).trans (le_max_left _ _)) (T.mem_first s)
  have ht : t.val ∈ T.times n := T.increasing (le_max_right _ _) (T.mem_first t)
  apply T.push_cancel r (show r.val ∈ T.times n from hr)
  rw [← Kernel.comp_assoc, T.square r s hrs hr hs, Kernel.comp_assoc,
    T.square s t hst hs ht, ← Kernel.comp_assoc, (T.flow n).kernel_comp,
    T.square r t (hrs.trans hst) hr ht]

private theorem global_markov (s t : T.domain) (hst : s ≤ t) :
    IsMarkovKernel (T.kernel s t hst) := by
  let n := max (T.first s) (T.first t)
  have hs : s.val ∈ T.times n := T.increasing (le_max_left _ _) (T.mem_first s)
  have ht : t.val ∈ T.times n := T.increasing (le_max_right _ _) (T.mem_first t)
  rw [T.kernel_eq_rowAt s t hst hs ht, rowAt]
  let := Kernel.IsMarkovKernel.map ((T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst)
    (T.identify s hs).symm.continuous.measurable
  infer_instance

/-- The metric flow on the full union of actual times. The Gaussian
regularization axiom and all compositions are transported from a common stage. -/
def globalFlow : MetricFlow.{u} T.domain where
  Slice := T.Fiber
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel := T.kernel
  markov := T.global_markov
  kernel_refl := T.global_refl
  kernel_comp := T.global_comp
  gaussian_regularization s t hst K u hu hb hi := by
    let n := max (T.first s) (T.first t)
    have hs : s.val ∈ T.times n := T.increasing (le_max_left _ _) (T.mem_first s)
    have ht : t.val ∈ T.times n := T.increasing (le_max_right _ _) (T.mem_first t)
    let a := T.identify s hs
    let b := T.identify t ht
    let v := u ∘ a.symm
    have hv : Measurable v := hu.comp a.symm.continuous.measurable
    have hpres (x : T.Fiber t) :
        (∫ y, u y ∂T.kernel s t hst.le x) =
        ∫ y, v y ∂((T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst.le (b x)) := by
      rw [T.kernel_eq_rowAt s t hst.le hs ht, T.rowAt_apply]
      exact integral_map a.symm.continuous.measurable.aemeasurable hu.aestronglyMeasurable
    have hinit (hK : 0 < K) := hi hK
    have hh := (T.flow n).gaussian_regularization ⟨s, hs⟩ ⟨t, ht⟩ hst K v hv
      (fun y => hb (a.symm y)) (fun hK => by
        obtain ⟨f, hf, he⟩ := hinit hK
        exact ⟨f ∘ a.symm, (fun y z => (hf _ _).trans_eq
          (congrArg (fun d => _ * d) (a.symm.isometry y z))), fun y => he (a.symm y)⟩)
    rcases hh with ⟨c,hc⟩ | ⟨f,hf,he⟩
    · exact Or.inl ⟨c, fun x => (hpres x).trans (hc (b x))⟩
    · exact Or.inr ⟨f ∘ b, (fun y z => (hf _ _).trans_eq
        (congrArg (fun d => _ * d) (b.isometry y z))), fun x => (hpres x).trans (he (b x))⟩

/-- Transport of a backward evolution started from an arbitrary measure
on a global fiber to a window carrying both endpoint times. -/
theorem map_kernel_comp (s t : T.domain) (hst : s ≤ t) {n : ℕ}
    (hs : s.val ∈ T.times n) (ht : t.val ∈ T.times n) (ν : Measure (T.Fiber t)) :
    (T.kernel s t hst ∘ₘ ν).map (T.identify s hs) =
      (T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst ∘ₘ ν.map (T.identify t ht) := by
  calc
    _ = T.push s hs ∘ₘ (T.kernel s t hst ∘ₘ ν) := Measure.deterministic_comp_eq_map _ |>.symm
    _ = ((T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst ∘ₖ T.push t ht) ∘ₘ ν := by
      rw [Measure.comp_assoc, T.square s t hst hs ht]
    _ = _ := by rw [← Measure.comp_assoc, push, Measure.deterministic_comp_eq_map]

end Bamler.MetricFlow.MeasuredWindowTower
