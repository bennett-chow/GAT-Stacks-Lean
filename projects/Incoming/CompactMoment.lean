/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Set MeasureTheory
open scoped Topology

namespace MMPCheck

/-- On a finite measure space a smaller positive inverse exponent works on
the same set. At zeros of the density both negative powers vanish. -/
private theorem smaller_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {J : X → ℝ} (mj : Measurable J) (hj : ∀ z, 0 ≤ J z)
    {s : Set X} {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hi : IntegrableOn (fun x => J x ^ (-a)) s μ) :
    IntegrableOn (fun x => J x ^ (-b)) s μ := by
  have h := (integrable_const (μ := μ.restrict s) (1 : ℝ)).add hi.integrable
  refine h.mono' (mj.pow_const (-b)).aestronglyMeasurable (ae_of_all _ ?_)
  intro x
  change ‖J x ^ (-b)‖ ≤ 1 + J x ^ (-a)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hj x) _)]
  rcases le_total (J x) 1 with hx | hx
  · have he := Real.rpow_le_rpow_of_exponent_ge_of_imp (hj x) hx (neg_le_neg hba)
      (fun _ hz => (neg_ne_zero.mpr hb.ne' hz).elim)
    exact he.trans (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hb.le)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (hj x) _))

/-- A single positive inverse exponent suffices on the compact space.
The local exponents may vary from point to point. -/
theorem compact_moment {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {J : X → ℝ} (mj : Measurable J) (hj : ∀ z, 0 ≤ J z)
    (h : ∀ z : X, ∃ a : ℝ, 0 < a ∧ IntegrableAtFilter (fun x => J x ^ (-a)) (𝓝 z) μ) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x => J x ^ (-a)) μ := by
  let good := fun s : Set X =>
    ∃ a : ℝ, 0 < a ∧ IntegrableOn (fun x => J x ^ (-a)) s μ
  suffices done : good univ by
    obtain ⟨a, ha, hi⟩ := done
    exact ⟨a, ha, integrableOn_univ.mp hi⟩
  refine isCompact_univ.induction_on (p := good) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, integrableOn_empty⟩
  · rintro s t hst ⟨a, ha, hi⟩
    exact ⟨a, ha, hi.mono_set hst⟩
  · rintro s t ⟨a, ha, hs⟩ ⟨b, hb, ht⟩
    have hm := lt_min ha hb
    exact ⟨min a b, hm, (smaller_moment mj hj hm (min_le_left _ _) hs).union
      (smaller_moment mj hj hm (min_le_right _ _) ht)⟩
  intro z _
  obtain ⟨a, ha, s, hs, hi⟩ := h z
  exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, a, ha, hi⟩

end MMPCheck
end
