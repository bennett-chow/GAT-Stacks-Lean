/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SingularBranch

/-!
# Collapsing the past of a metric flow to points

An abstract device for the neckpinch examples of Bamler, *Compactness theory of the space of
super Ricci flows*, Inventiones 2023, Example 4.13 (arXiv 2008.09298v2,
`Ex_neckpinch_continuity`). At a non-degenerate neckpinch the conjugate heat kernels of points
on opposite sides of the pinch become indistinguishable in the past. The extreme abstract form
of this mechanism collapses every slice before a given time to a single point.

Let `F` be a metric flow over `I`, `b t` a base point of every slice and `A ⊆ ℝ` an upper set
of times (the "future"). Then:

* `freezeFlow F b A hA`: the same slices, the kernels of `F` into the times of `A`, and the
  point mass `δ_{b s}` as the kernel from a later time into every time `s ∉ A`. Every strict-past
  heat flow into a time outside `A` is constant, so the Gaussian law holds.
* `collapseFlow F b A hA`: its branch (`SingularBranch`) keeping the whole slice at the times of
  `A` and only the base point at the other times. Its slices outside `A` are single points
  (`subsingleton_collapseFlow_slice`). The branch condition holds by construction
  (`freezeFlow_isBackwardInvariant`): every strictly backward kernel into a time outside `A` is
  the point mass at the base point.
* `H`-concentration passes from `F` to both flows (`IsHConcentrated.collapseFlow`).

This is a construction on abstract metric flows; no Ricci flow is involved.
-/

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I) (b : ∀ t, F.Slice t) (A : Set ℝ)

open Classical in
/-- The frozen kernel: the kernel of `F` into the times of `A` and at equal times, and the
point mass at the base point into the other times. -/
def freezeKernel (s t : I) (hst : s ≤ t) : Kernel (F.Slice t) (F.Slice s) :=
  if (s : ℝ) ∈ A ∨ s = t then F.kernel s t hst else Kernel.const _ (Measure.dirac (b s))

variable {F b A}

theorem freezeKernel_of_mem_or_eq {s t : I} (hst : s ≤ t) (h : (s : ℝ) ∈ A ∨ s = t) :
    F.freezeKernel b A s t hst = F.kernel s t hst := by
  rw [freezeKernel, ite_eq_left h]

theorem freezeKernel_of_notMem {s t : I} (hst : s ≤ t) (hs : (s : ℝ) ∉ A) (hne : s ≠ t) :
    F.freezeKernel b A s t hst = Kernel.const _ (Measure.dirac (b s)) := by
  rw [freezeKernel, ite_eq_right (by tauto)]

/-- The frozen kernel into a time `s` depends on the set of times only through `s`. -/
theorem freezeKernel_congr {A' : Set ℝ} {s t : I} (hst : s ≤ t) (h : (s : ℝ) ∈ A ↔ (s : ℝ) ∈ A') :
    F.freezeKernel b A s t hst = F.freezeKernel b A' s t hst := by
  by_cases h' : (s : ℝ) ∈ A ∨ s = t
  · rw [freezeKernel_of_mem_or_eq hst h', freezeKernel_of_mem_or_eq hst (h'.imp_left h.mp)]
  · have hs : (s : ℝ) ∉ A := fun hs => h' (Or.inl hs)
    have hne : s ≠ t := fun he => h' (Or.inr he)
    rw [freezeKernel_of_notMem hst hs hne,
      freezeKernel_of_notMem hst (fun hs' => hs (h.mpr hs')) hne]

instance freezeKernel_isMarkovKernel (s t : I) (hst : s ≤ t) :
    IsMarkovKernel (F.freezeKernel b A s t hst) := by
  by_cases h : (s : ℝ) ∈ A ∨ s = t
  · rw [freezeKernel_of_mem_or_eq hst h]
    infer_instance
  · rw [freezeKernel_of_notMem hst (fun hs => h (Or.inl hs)) (fun he => h (Or.inr he))]
    infer_instance

variable (F b)

/-- The flow `F` with every slice outside the upper set `A` of times frozen at its base point:
the kernels into the times of `A` are those of `F`, and every kernel from a later time into a
time `s ∉ A` is the point mass `δ_{b s}`. -/
def freezeFlow (hA : IsUpperSet A) : MetricFlow.{u} I where
  Slice := F.Slice
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel := F.freezeKernel b A
  markov _ _ _ := inferInstance
  kernel_refl t := by rw [freezeKernel_of_mem_or_eq le_rfl (Or.inr rfl), F.kernel_refl]
  kernel_comp r s t hrs hst := by
    by_cases hr : (r : ℝ) ∈ A
    · have hs : (s : ℝ) ∈ A := hA (show (r : ℝ) ≤ s from hrs) hr
      rw [freezeKernel_of_mem_or_eq hrs (Or.inl hr), freezeKernel_of_mem_or_eq hst (Or.inl hs),
        freezeKernel_of_mem_or_eq (hrs.trans hst) (Or.inl hr)]
      exact F.kernel_comp r s t hrs hst
    · rcases eq_or_ne r s with rfl | hrs'
      · rw [freezeKernel_of_mem_or_eq hrs (Or.inr rfl), F.kernel_refl, Kernel.id_comp]
      · have hrt : r ≠ t := fun h => hrs' (le_antisymm hrs (h ▸ hst))
        rw [freezeKernel_of_notMem hrs hr hrs', freezeKernel_of_notMem (hrs.trans hst) hr hrt]
        exact Kernel.const_comp' _ _
  gaussian_regularization s t hst T u hu hb hi := by
    by_cases hs : (s : ℝ) ∈ A
    · rw [freezeKernel_of_mem_or_eq hst.le (Or.inl hs)]
      exact F.gaussian_regularization s t hst T u hu hb hi
    · left
      refine ⟨u (b s), fun x => ?_⟩
      rw [freezeKernel_of_notMem hst.le hs hst.ne, Kernel.const_apply, integral_dirac]

variable {F b}

theorem freezeFlow_kernel (hA : IsUpperSet A) (s t : I) (hst : s ≤ t) :
    (F.freezeFlow b hA).kernel s t hst = F.freezeKernel b A s t hst := rfl

/-- `H`-concentration passes to the frozen flow, with the same `H`. -/
theorem IsHConcentrated.freezeFlow {H : ℝ≥0} (hF : F.IsHConcentrated H) (hA : IsUpperSet A) :
    (F.freezeFlow b hA).IsHConcentrated H := by
  intro s t hst
  change ∀ x y : F.Slice t,
    metricVariance (F.freezeKernel b A s t hst x) (F.freezeKernel b A s t hst y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ)))
  intro x y
  by_cases h : (s : ℝ) ∈ A ∨ s = t
  · rw [freezeKernel_of_mem_or_eq hst h]
    exact hF s t hst x y
  · rw [freezeKernel_of_notMem hst (fun hs => h (Or.inl hs)) (fun he => h (Or.inr he)),
      Kernel.const_apply, Kernel.const_apply, metricVariance_dirac_dirac, edist_self]
    simp

/-- The frozen flow is backward invariant on the pointed slices of `A`. -/
theorem freezeFlow_isBackwardInvariant (hA : IsUpperSet A) :
    (F.freezeFlow b hA).IsBackwardInvariant (pointedSliceSet (F := F.freezeFlow b hA) b A) := by
  intro s t hst
  by_cases hs : (s : ℝ) ∈ A
  · exact fun _ _ => Eventually.of_forall fun _ => Or.inl hs
  · change ∀ x : F.Slice t, x ∈ pointedSliceSet (F := F) b A t →
      ∀ᵐ y ∂(F.freezeKernel b A s t hst.le x), y ∈ pointedSliceSet (F := F) b A s
    intro x _
    rw [freezeKernel_of_notMem hst.le hs hst.ne, Kernel.const_apply]
    exact (ae_dirac_iff (isClosed_pointedSliceSet (F := F) b A s).measurableSet).mpr (Or.inr rfl)

variable (F b)

/-- **The past-collapsed flow.** The branch of the frozen flow keeping the whole slice of `F` at
the times of the upper set `A` and only the base point at every other time. -/
def collapseFlow (hA : IsUpperSet A) : MetricFlow.{u} I :=
  (F.freezeFlow b hA).branchFlow (pointedSliceSet (F := F.freezeFlow b hA) b A)
    (isClosed_pointedSliceSet (F := F.freezeFlow b hA) b A) (freezeFlow_isBackwardInvariant hA)

variable {F b}

/-- The base point of a slice of the past-collapsed flow. -/
def collapseBase (hA : IsUpperSet A) (t : I) : (F.collapseFlow b hA).Slice t :=
  ⟨b t, Or.inr rfl⟩

/-- Outside `A` every slice of the past-collapsed flow is a single point. -/
theorem subsingleton_collapseFlow_slice (hA : IsUpperSet A) {t : I} (ht : (t : ℝ) ∉ A) :
    Subsingleton ((F.collapseFlow b hA).Slice t) :=
  subsingleton_pointedSliceSet (F := F) b A ht

/-- Inclusion recovers the frozen kernels. -/
theorem collapseFlow_map_kernel (hA : IsUpperSet A) (s t : I) (hst : s ≤ t)
    (x : (F.collapseFlow b hA).Slice t) :
    ((F.collapseFlow b hA).kernel s t hst x).map Subtype.val =
      F.freezeKernel b A s t hst x.val :=
  (F.freezeFlow b hA).branchFlow_map_kernel _ _ _ s t hst x

/-- Into a time of `A`, inclusion recovers the kernels of `F`. -/
theorem collapseFlow_map_kernel_of_mem (hA : IsUpperSet A) {s t : I} (hst : s ≤ t)
    (hs : (s : ℝ) ∈ A) (x : (F.collapseFlow b hA).Slice t) :
    ((F.collapseFlow b hA).kernel s t hst x).map Subtype.val = F.kernel s t hst x.val := by
  rw [collapseFlow_map_kernel, freezeKernel_of_mem_or_eq hst (Or.inl hs)]

/-- Into a time outside `A`, every strictly backward kernel is the point mass at the base
point. -/
theorem collapseFlow_kernel_of_notMem (hA : IsUpperSet A) {s t : I} (hst : s < t)
    (hs : (s : ℝ) ∉ A) (x : (F.collapseFlow b hA).Slice t) :
    (F.collapseFlow b hA).kernel s t hst.le x = Measure.dirac (collapseBase hA s) := by
  apply (F.freezeFlow b hA).branchFlow_kernel_eq_dirac _ _ _ s t hst.le x (collapseBase hA s)
  change F.freezeKernel b A s t hst.le x.val = Measure.dirac (b s)
  rw [freezeKernel_of_notMem hst.le hs hst.ne]
  rfl

/-- Evolving any probability into a strictly earlier time outside `A` gives the point mass at
the base point. -/
theorem collapseFlow_comp_of_notMem (hA : IsUpperSet A) {s t : I} (hst : s < t)
    (hs : (s : ℝ) ∉ A) (μ : Measure ((F.collapseFlow b hA).Slice t)) [IsProbabilityMeasure μ] :
    (F.collapseFlow b hA).kernel s t hst.le ∘ₘ μ = Measure.dirac (collapseBase hA s) := by
  have hk : (F.collapseFlow b hA).kernel s t hst.le =
      Kernel.const _ (Measure.dirac (collapseBase hA s)) := by
    ext x : 1
    rw [collapseFlow_kernel_of_notMem hA hst hs, Kernel.const_apply]
  rw [hk, Measure.const_comp, measure_univ, one_smul]

/-- `H`-concentration passes to the past-collapsed flow, with the same `H`. -/
theorem IsHConcentrated.collapseFlow {H : ℝ≥0} (hF : F.IsHConcentrated H) (hA : IsUpperSet A) :
    (F.collapseFlow b hA).IsHConcentrated H :=
  (hF.freezeFlow hA).branchFlow

end Bamler.MetricFlow
