/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartKernelPairing

/-! # The integrated local residual bound uses the original subprobability mass -/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
universe u

open Classical in
/-- A compactly supported smooth test on a regular chart gains at most
the length of the band times its upper bound for the heat residual. The
constant is independent of the mass captured by the chart. -/
theorem closedRegularChart_actual_pairing_increment_le {I : Set ℝ} (F : MetricFlow.{u} I)
    (φ : F.RegularChart) {l r : ℝ} (hJ : Ioo l r ⊆ φ.times)
    (μ : (F.restrict (hJ.trans φ.times_subset)).ConjugateHeatFlow)
    (v : ℝ → φ.Carrier → ℝ) {K : Set φ.Carrier} (hK : IsCompact K)
    (hv : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) 1
      (fun p : ℝ × φ.Carrier => v p.1 p.2) (Ioo l r ×ˢ univ))
    (hs : ∀ t ∈ Ioo l r, ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (v t))
    (hzero : ∀ t ∈ Ioo l r, ∀ x ∉ K, v t x = 0)
    {a b B : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (hab : a ≤ b) (hB : 0 ≤ B)
    (hres : ∀ t ∈ Ioo a b, ∀ x, heatOperator φ.metric v t x ≤ B) :
    let ν (s : ℝ) : Measure φ.Carrier := if h : s ∈ Ioo l r then
      Measure.comap (φ.slice ⟨s, hJ h⟩) (μ.probability ⟨s, h⟩).toMeasure else 0
    (∫ x, v b x ∂ν b) - (∫ x, v a x ∂ν a) ≤ B * (b-a) := by
  intro ν
  let A (t : ℝ) := ∫ x, v t x ∂ν t
  have hd (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt A
      (∫ x, heatOperator φ.metric v t x ∂ν t) t := by
    obtain ⟨c, hlc, hct⟩ := exists_between ht.1
    obtain ⟨d, htd, hdr⟩ := exists_between ht.2
    have sub : Ioo c d ⊆ Ioo l r := Ioo_subset_Ioo hlc.le hdr.le
    exact closedRegularChart_hasDerivAt_actual_pairing F φ hJ μ ⟨hlc, hct.trans ht.2⟩
      ⟨ht.1.trans htd, hdr⟩ (hct.trans htd).le v hK (hv.mono (prod_mono sub subset_rfl))
      (fun s h => hs s (sub h)) (fun s h => hzero s (sub h)) ⟨hct, htd⟩
  have hall : Icc a b ⊆ Ioo l r := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt hb.2⟩
  apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun t ht => (hd t (hall ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (hall (interior_subset ht))).differentiableAt.differentiableWithinAt)
    _ a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  intro t ht
  rw [interior_Icc] at ht
  have hm := hall (Ioo_subset_Icc_self ht)
  have hmass : ν t univ ≤ 1 := by
    change (if h : t ∈ Ioo l r then _ else (0 : Measure φ.Carrier)) univ ≤ 1
    rw [dite_eq_left hm]
    exact (Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet).trans prob_le_one
  have : IsFiniteMeasure (ν t) := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  rw [(hd t hm).deriv]
  by_cases hi : Integrable (heatOperator φ.metric v t) (ν t)
  · calc
      _ ≤ ∫ _ : φ.Carrier, B ∂ν t :=
        integral_mono hi (integrable_const B) (hres t ht)
      _ ≤ B := by
        rw [integral_const, smul_eq_mul]
        apply mul_le_of_le_one_left hB
        simpa only [Measure.real, ENNReal.toReal_one] using
          ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hmass
  · simpa only [integral_undef hi] using hB

end RicciFlow.VolumeDichotomy
