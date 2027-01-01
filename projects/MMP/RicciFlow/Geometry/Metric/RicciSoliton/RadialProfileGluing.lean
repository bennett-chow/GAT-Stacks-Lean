/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.PositiveLocalExtension
import RicciFlow.Analysis.Calculus.TwoSwitchGluing
import RicciFlow.Geometry.Metric.RicciSoliton.RadialGermTransport

/-! # Global profiles from a genuine original radial overlap -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace DifferentialGeometry.Geometry
open Riemannian

/-- Actual local profiles and a smooth positive steady radial tail agreeing on
an open interval glue to globally smooth positive squared-radius profiles. The
negative-side extension is used only below zero; every positive residual is proved
from an actual original or tail equation, including at the switch by germ equality. -/
theorem exists_global_profiles_of_radial_overlap {A B W f : ℝ → ℝ} {d r₀ a b : ℝ}
    (hd : 0 < d) (hr₀ : 0 < r₀) (ha : r₀ < a) (hab : a < b) (had : a ^ 2 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (hA0 : 0 < A 0) (hpos : ∀ s ∈ Icc (0 : ℝ) (a ^ 2), 0 < A s)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0)
    (hW : ContDiffOn ℝ ∞ W (Ioi r₀)) (hf : ContDiffOn ℝ ∞ f (Ioi r₀))
    (htail : ∀ r ∈ Ioi r₀, 0 < W r ∧
      deriv (deriv f) r = 2 * deriv (deriv W) r / W r ∧
      1 - deriv W r ^ 2 - W r * deriv (deriv W) r + W r * deriv W r * deriv f r = 0)
    (hwm : EqOn W (fun r => r * A (r ^ 2)) (Ioo r₀ b))
    (hfm : EqOn f (fun r => B (r ^ 2)) (Ioo r₀ b)) :
    ∃ G H : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ H ∧ (∀ s, 0 < G s) ∧
      G =ᶠ[𝓝 0] A ∧ H =ᶠ[𝓝 0] B ∧
      G =ᶠ[𝓝 (a ^ 2)] A ∧ H =ᶠ[𝓝 (a ^ 2)] B ∧
      (∀ s ∈ Ioc (0 : ℝ) (a ^ 2), G s = A s ∧ H s = B s) ∧
      (∀ s ∈ Ioi (a ^ 2), G s = W (Real.sqrt s) / Real.sqrt s ∧ H s = f (Real.sqrt s)) ∧
      ∀ s : ℝ, 0 < s →
        radialSteadyRadialResidual G H s = 0 ∧ radialSteadyTangentialResidual G H s = 0 := by
  have hap : 0 < a := hr₀.trans ha
  have hc : 0 < a ^ 2 := sq_pos_of_pos hap
  have hlc : r₀ ^ 2 < a ^ 2 := by nlinarith
  let At : ℝ → ℝ := fun s => W (Real.sqrt s) / Real.sqrt s
  let Bt : ℝ → ℝ := fun s => f (Real.sqrt s)
  have hrad (s : ℝ) (hs : s ∈ Ioi (r₀ ^ 2)) : 0 < s ∧ r₀ < Real.sqrt s := by
    change r₀ ^ 2 < s at hs
    have hp : 0 < s := lt_of_le_of_lt (sq_nonneg r₀) hs
    have he := Real.sq_sqrt hp.le
    exact ⟨hp, by nlinarith [Real.sqrt_nonneg s]⟩
  have hAt : ContDiffOn ℝ ∞ At (Ioi (r₀ ^ 2)) := by
    intro s hs
    have hp := hrad s hs
    have hsq := Real.contDiffAt_sqrt (n := ∞) (ne_of_gt hp.1)
    exact (((hW.contDiffAt (Ioi_mem_nhds hp.2)).comp s hsq).div hsq
      (ne_of_gt (Real.sqrt_pos.2 hp.1))).contDiffWithinAt
  have hBt : ContDiffOn ℝ ∞ Bt (Ioi (r₀ ^ 2)) := by
    intro s hs
    have hp := hrad s hs
    exact ((hf.contDiffAt (Ioi_mem_nhds hp.2)).comp s
      (Real.contDiffAt_sqrt (n := ∞) (ne_of_gt hp.1))).contDiffWithinAt
  have hnear : ∀ᶠ s in 𝓝 (a ^ 2), Real.sqrt s ∈ Ioo r₀ b ∧ 0 < s := by
    have hn : ∀ᶠ s in 𝓝 (a ^ 2), Real.sqrt s ∈ Ioo r₀ b :=
      Real.continuous_sqrt.continuousAt.eventually
        (Ioo_mem_nhds (by simpa only [Real.sqrt_sq hap.le] using ha)
          (by simpa only [Real.sqrt_sq hap.le] using hab))
    filter_upwards [hn, Ioi_mem_nhds hc] with s hs hp
    exact ⟨hs, hp⟩
  have hjA : A =ᶠ[𝓝 (a ^ 2)] At := by
    filter_upwards [hnear] with s hs
    dsimp [At]
    rw [hwm hs.1]
    dsimp only
    rw [Real.sq_sqrt hs.2.le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hs.2)]
  have hjB : B =ᶠ[𝓝 (a ^ 2)] Bt := by
    filter_upwards [hnear] with s hs
    dsimp [Bt]
    rw [hfm hs.1]
    dsimp only
    rw [Real.sq_sqrt hs.2.le]
  obtain ⟨ε, hε, _, Ae, Be, hAe, hBe, hAep, hAeA, hBeB⟩ :=
    exists_pos_contDiff_extensions hd hA hB hA0
  have hn₀ : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  let G : ℝ → ℝ := fun s => if s ≤ 0 then Ae s else if s ≤ a ^ 2 then A s else At s
  let H : ℝ → ℝ := fun s => if s ≤ 0 then Be s else if s ≤ a ^ 2 then B s else Bt s
  obtain ⟨hG, hG0, hGc⟩ := two_switch_smooth hd hc had hlc hAe hA hAt
    (hAeA.eventuallyEq_of_mem hn₀) hjA
  obtain ⟨hH, hH0, hHc⟩ := two_switch_smooth hd hc had hlc hBe hB hBt
    (hBeB.eventuallyEq_of_mem hn₀) hjB
  have hGin (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (a ^ 2)) : G s = A s ∧ H s = B s := by
    simp [G, H, not_le_of_gt hs.1, hs.2]
  have hout (s : ℝ) (hs : a ^ 2 < s) : G s = At s ∧ H s = Bt s := by
    simp [G, H, not_le_of_gt (hc.trans hs), not_le_of_gt hs]
  have hGpos (s : ℝ) : 0 < G s := by
    by_cases hs : s ≤ 0
    · simpa only [G, ite_eq_left hs] using hAep s
    · have hp := lt_of_not_ge hs
      by_cases hc' : s ≤ a ^ 2
      · rw [(hGin s ⟨hp, hc'⟩).1]
        exact hpos s ⟨hp.le, hc'⟩
      · have ht : r₀ ^ 2 < s := hlc.trans (lt_of_not_ge hc')
        rw [(hout s (lt_of_not_ge hc')).1]
        exact div_pos (htail _ (hrad s ht).2).1 (Real.sqrt_pos.2 hp)
  refine ⟨G, H, hG, hH, hGpos, hG0, hH0, hGc, hHc, hGin, hout, ?_⟩
  intro s hs
  by_cases hsc : s ≤ a ^ 2
  · have hGs : G =ᶠ[𝓝 s] A := by
      by_cases he : s = a ^ 2
      · simpa only [he] using hGc
      · filter_upwards [Ioo_mem_nhds hs (lt_of_le_of_ne hsc he)] with t ht
        exact (hGin t ⟨ht.1, ht.2.le⟩).1
    have hHs : H =ᶠ[𝓝 s] B := by
      by_cases he : s = a ^ 2
      · simpa only [he] using hHc
      · filter_upwards [Ioo_mem_nhds hs (lt_of_le_of_ne hsc he)] with t ht
        exact (hGin t ⟨ht.1, ht.2.le⟩).2
    obtain ⟨hr, ht⟩ := radialSteadyResiduals_congr_of_eventuallyEq hGs hHs
    rw [hr, ht]
    exact heq s ⟨hs, hsc.trans_lt had⟩
  · have hcs : a ^ 2 < s := lt_of_not_ge hsc
    have hGs : G =ᶠ[𝓝 s] At := by
      filter_upwards [Ioi_mem_nhds hcs] with t ht
      exact (hout t ht).1
    have hHs : H =ᶠ[𝓝 s] Bt := by
      filter_upwards [Ioi_mem_nhds hcs] with t ht
      exact (hout t ht).2
    have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    obtain ⟨hwg, hfg⟩ := tail_formulas_give_radial_germs hr
      (by simpa only [Real.sq_sqrt hs.le] using hGs)
      (by simpa only [Real.sq_sqrt hs.le] using hHs)
    obtain ⟨hp, hrr, htt⟩ := htail _ (hrad s (hlc.trans hcs)).2
    have hh := residuals_from_actual_radial_germs hG hH hr hwg hfg (ne_of_gt hp) hrr htt
    simpa only [Real.sq_sqrt hs.le] using hh

end DifferentialGeometry.Geometry
