/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Recovering the original coordinate from a product-almost-everywhere representative -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Product-a.e. equality determines separately continuous representatives on
an entire closed time band, including both endpoints. The spatial measure is
only required to be positive on nonempty open sets. -/
theorem eq_on_closed_band_of_product_ae_eq
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) [ν.IsOpenPosMeasure] [SFinite ν]
    {a b : ℝ} (hab : a < b) (u v : ℝ → X → ℝ)
    (hu : ∀ t ∈ Icc a b, Continuous (u t))
    (hv : ∀ t ∈ Icc a b, Continuous (v t))
    (hut : ∀ x, ContinuousOn (fun t => u t x) (Icc a b))
    (hvt : ∀ x, ContinuousOn (fun t => v t x) (Icc a b))
    (hae : (Function.uncurry u) =ᵐ[(volume.restrict (Icc a b)).prod ν]
      Function.uncurry v) :
    ∀ t ∈ Icc a b, ∀ x, u t x = v t x := by
  have hslice : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, u t x = v t x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae, ae_restrict_mem measurableSet_Icc]
      with t ht htime
    exact congrFun (Measure.eq_of_ae_eq ht (hu t htime) (hv t htime))
  intro t ht x
  have htime : (fun s => u s x) =ᵐ[volume.restrict (Icc a b)] fun s => v s x :=
    hslice.mono fun s hs => hs x
  have hopen : EqOn (fun s => u s x) (fun s => v s x) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self htime) isOpen_Ioo
      ((hut x).mono Ioo_subset_Icc_self) ((hvt x).mono Ioo_subset_Icc_self)
  exact hopen.of_subset_closure (hut x) (hvt x) Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne]) ht

end RicciFlow.VolumeDichotomy
