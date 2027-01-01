/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import RicciFlow.Bamler.MetricFlow.KernelTimeTransfer

/-! # Backward mass of a P-star slice outside a larger neighborhood

The actual transition measure of a later point outside an enlarged neighborhood
assigns at most sqrt(H*elapsed-time)/spatial-gap to the smaller earlier slice.
This supplies a quantitative heat-flow leakage estimate for the non-timewise
step in Bamler III Lem_nu_Pstar_bound. No choice of H-centers is needed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
namespace Bamler.MetricFlow
universe u

/-- An H-concentrated flow has uniformly small backward mass in the earlier
P-star slice when the later point lies outside an enlarged P-star neighborhood.
All measures and points are original; equal transition times are allowed. -/
theorem kernel_parabolicNeighborhood_slice_le_of_not_mem
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (x : SpaceTime F) (A₀ A₁ Tm₀ Tm₁ Tp₀ Tp₁ : ℝ≥0)
    (hA : A₀ < A₁) (hTm : Tm₀ ≤ Tm₁)
    (hb₀ : (x.time : ℝ) - Tm₀ ∈ I) (hb₁ : (x.time : ℝ) - Tm₁ ∈ I)
    (s t : I) (hs : (x.time : ℝ) - Tm₀ ≤ s) (hst : s ≤ t)
    (ht : (t : ℝ) ≤ (x.time : ℝ) + Tp₁) (y : F.Slice t)
    (hy : (⟨t, y⟩ : SpaceTime F) ∉ parabolicNeighborhood F x A₁ Tm₁ Tp₁ hb₁) :
    F.kernel s t hst y
      {z | (⟨s, z⟩ : SpaceTime F) ∈ parabolicNeighborhood F x A₀ Tm₀ Tp₀ hb₀} ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) /
        ((A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞)) := by
  let b₀ : I := ⟨(x.time : ℝ) - Tm₀, hb₀⟩
  let b₁ : I := ⟨(x.time : ℝ) - Tm₁, hb₁⟩
  have hb : b₁ ≤ b₀ := by
    change (x.time : ℝ) - Tm₁ ≤ (x.time : ℝ) - Tm₀
    exact sub_le_sub_left (by exact_mod_cast hTm) _
  have hb₀x : b₀ ≤ x.time := by
    exact sub_le_self _ Tm₀.coe_nonneg
  have hb₁x : b₁ ≤ x.time := by
    exact sub_le_self _ Tm₁.coe_nonneg
  have hb₁s : b₁ ≤ s := hb.trans hs
  have hb₁t : b₁ ≤ t := hb₁s.trans hst
  let cost := fun z : F.Slice s => wassersteinOnePrimal
    (F.kernelProbability b₁ s hb₁s z) (F.kernelProbability b₁ t hb₁t y)
  have hfar : (A₁ : ℝ≥0∞) ≤ wassersteinOnePrimal
      (F.kernelProbability b₁ x.time hb₁x x.point) (F.kernelProbability b₁ t hb₁t y) :=
    le_of_not_gt fun h => hy ⟨hb₁t, ht, h⟩
  have hsep (z : F.Slice s)
      (hz : (⟨s, z⟩ : SpaceTime F) ∈ parabolicNeighborhood F x A₀ Tm₀ Tp₀ hb₀) :
      (A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞) ≤ cost z := by
    obtain ⟨hzbase, _, hzcost⟩ := hz
    have hclose := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b₁ b₀ x.time s hb hb₀x hzbase x.point z).trans_lt hzcost
    apply tsub_le_iff_right.mpr
    calc
      (A₁ : ℝ≥0∞) ≤ wassersteinOnePrimal
          (F.kernelProbability b₁ x.time hb₁x x.point)
          (F.kernelProbability b₁ t hb₁t y) := hfar
      _ ≤ wassersteinOnePrimal (F.kernelProbability b₁ x.time hb₁x x.point)
          (F.kernelProbability b₁ s hb₁s z) + cost z :=
        wassersteinOnePrimal_triangle _ _ _
      _ ≤ (A₀ : ℝ≥0∞) + cost z := add_le_add hclose.le le_rfl
      _ = cost z + (A₀ : ℝ≥0∞) := add_comm _ _
  have hcost : Measurable cost :=
    F.measurable_wassersteinOnePrimal_kernel_to_kernel b₁ s t hb₁s hb₁t y
  have hgap₀ : (A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (tsub_pos_iff_lt.mpr (by exact_mod_cast hA))
  have hgap_top : (A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞) ≠ ∞ :=
    ne_of_lt ((tsub_le_self : (A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞) ≤ A₁).trans_lt
      ENNReal.coe_lt_top)
  refine (measure_mono (fun z hz => hsep z hz)).trans ?_
  exact (meas_ge_le_lintegral_div hcost.aemeasurable hgap₀ hgap_top).trans
    (ENNReal.div_le_div_right
      (F.lintegral_wassersteinOnePrimal_kernel_le_sqrt_time hH b₁ s t hb₁s hst y) _)

end Bamler.MetricFlow
