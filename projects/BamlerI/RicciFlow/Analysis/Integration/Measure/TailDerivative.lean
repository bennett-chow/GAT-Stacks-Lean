/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Real

/-! # Derivatives of finite tails from local band integrals -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration.Measure

/-- A locally valid band integral formula gives the derivative of the strict
tail. Only tails above the fixed lower threshold must be finite. -/
theorem hasDerivAt_tail_of_local_band_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hf : Measurable f) {a s b : ℝ} (has : a < s) (hsb : s < b)
    (hfinite : μ {x | a < f x} ≠ ∞) {B : ℝ → ℝ} (hB : Continuous B)
    (hband : ∀ t ∈ Ioo a b,
      μ.real {x | t < f x ∧ f x ≤ b} = ∫ r in t..b, B r) :
    HasDerivAt (fun t => μ.real {x | t < f x}) (-B s) s := by
  have hder := (intervalIntegral.integral_hasDerivAt_left
    (hB.intervalIntegrable s b) hB.stronglyMeasurable.stronglyMeasurableAtFilter
    hB.continuousAt).const_add (μ.real {x | b < f x})
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds has hsb] with t ht
  have htf : μ {x | t < f x} ≠ ∞ :=
    measure_ne_top_of_subset (fun _ hx => ht.1.trans hx) hfinite
  have hbf : μ {x | b < f x} ≠ ∞ :=
    measure_ne_top_of_subset (fun _ hx => (has.trans hsb).trans hx) hfinite
  have hbandf : μ {x | t < f x ∧ f x ≤ b} ≠ ∞ :=
    measure_ne_top_of_subset (fun _ hx => hx.1) htf
  have hu : {x | t < f x ∧ f x ≤ b} ∪ {x | b < f x} = {x | t < f x} := by
    ext x
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact ht.2.trans h
    · intro h
      by_cases hb : f x ≤ b
      · exact Or.inl ⟨h, hb⟩
      · exact Or.inr (lt_of_not_ge hb)
  have hd : Disjoint {x | t < f x ∧ f x ≤ b} {x | b < f x} := by
    rw [disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy
  have h := measureReal_union hd (measurableSet_lt measurable_const hf) hbandf hbf
  rw [hu, hband t ht] at h
  exact h.trans (add_comm _ _)

end RicciFlow.Analysis.Integration.Measure
