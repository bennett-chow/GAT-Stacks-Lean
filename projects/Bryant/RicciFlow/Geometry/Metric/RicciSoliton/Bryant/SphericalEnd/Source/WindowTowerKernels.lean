/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MeasuredWindowTower
import Mathlib.Probability.Kernel.Composition.CompMap

/-! # Global kernels for the union of an increasing sequence of measured flows -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
universe u
namespace Bamler.MetricFlow.MeasuredWindowTower
variable (T : MeasuredWindowTower.{u})

/-- The two slices may first occur in different windows. Any window carrying
both determines their transition kernel in the chosen global fibers. -/
def rowAt (s t : T.domain) (hst : s ≤ t) {n : ℕ}
    (hs : s.val ∈ T.times n) (ht : t.val ∈ T.times n) :
    Kernel (T.Fiber t) (T.Fiber s) :=
  (((T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst).map (T.identify s hs).symm).comap
    (T.identify t ht) (T.identify t ht).continuous.measurable

theorem rowAt_apply (s t : T.domain) (hst : s ≤ t) {n : ℕ}
    (hs : s.val ∈ T.times n) (ht : t.val ∈ T.times n) (x : T.Fiber t) :
    T.rowAt s t hst hs ht x =
      ((T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst (T.identify t ht x)).map (T.identify s hs).symm := by
  rw [rowAt, Kernel.comap_apply, Kernel.map_apply _ (T.identify s hs).symm.continuous.measurable]

theorem rowAt_later (s t : T.domain) (hst : s ≤ t) {m n : ℕ} (h : m ≤ n)
    (hs : s.val ∈ T.times m) (ht : t.val ∈ T.times m) :
    T.rowAt s t hst hs ht = T.rowAt s t hst (T.increasing h hs) (T.increasing h ht) := by
  apply Kernel.ext
  intro x
  rw [T.rowAt_apply, T.rowAt_apply, T.identify_later t ht h]
  have hk := (T.between h).map_kernel ⟨s, hs⟩ ⟨t, ht⟩ hst (T.identify t ht x)
  let k := (T.flow m).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst (T.identify t ht x)
  let i := (T.between h).slice ⟨s, hs⟩
  let a := T.identify s (T.increasing h hs)
  have hfun : a.symm ∘ i = (T.identify s hs).symm := by
    funext y
    apply a.injective
    exact (a.apply_symm_apply (i y)).trans
      ((T.identify_later s hs h ((T.identify s hs).symm y)).trans
        (congrArg i ((T.identify s hs).apply_symm_apply y))).symm
  exact (congrArg (fun f => k.map f) hfun.symm).trans
    ((Measure.map_map a.symm.continuous.measurable i.continuous.measurable).symm.trans
      (congrArg (Measure.map a.symm) hk))

theorem rowAt_eq (s t : T.domain) (hst : s ≤ t) {m n : ℕ}
    (hs : s.val ∈ T.times m) (ht : t.val ∈ T.times m)
    (hs' : s.val ∈ T.times n) (ht' : t.val ∈ T.times n) :
    T.rowAt s t hst hs ht = T.rowAt s t hst hs' ht' :=
  (T.rowAt_later s t hst (le_max_left m n) hs ht).trans
    (T.rowAt_later s t hst (le_max_right m n) hs' ht').symm

/-- Backward kernel on the union. -/
def kernel (s t : T.domain) (hst : s ≤ t) : Kernel (T.Fiber t) (T.Fiber s) :=
  T.rowAt s t hst
    (T.increasing (le_max_left (T.first s) (T.first t)) (T.mem_first s))
    (T.increasing (le_max_right (T.first s) (T.first t)) (T.mem_first t))

theorem kernel_eq_rowAt (s t : T.domain) (hst : s ≤ t) {n : ℕ}
    (hs : s.val ∈ T.times n) (ht : t.val ∈ T.times n) :
    T.kernel s t hst = T.rowAt s t hst hs ht := T.rowAt_eq s t hst _ _ hs ht

theorem map_kernel (s t : T.domain) (hst : s ≤ t) {n : ℕ}
    (hs : s.val ∈ T.times n) (ht : t.val ∈ T.times n) (x : T.Fiber t) :
    (T.kernel s t hst x).map (T.identify s hs) =
      (T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst (T.identify t ht x) := by
  rw [T.kernel_eq_rowAt s t hst hs ht, T.rowAt_apply, Measure.map_map
    (T.identify s hs).continuous.measurable (T.identify s hs).symm.continuous.measurable,
    (T.identify s hs).self_comp_symm, Measure.map_id]

end Bamler.MetricFlow.MeasuredWindowTower
