/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Order.CompatibleTruncation
import RicciFlow.Bamler.Spacetime.ParabolicFutureCompatibility
/-! # A common positive future height for all finite radii below an extended radius
Actual unscathed neighborhoods and guarded fatal endpoints force one canonical
supremum height. The finite-radius neighborhood sets remain unchanged; no value
of an infinite radius is converted to a real number.
-/
set_option autoImplicit false
open Set
open scoped ENNReal
namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlowSpacetime I 𝓜}
/-- The bounded supremum of actual capped future heights is positive, bounded by
the extended squared radius, and gives the same neighborhood at every finite radius.
At any smaller radius exceeding its square root, the fatal endpoint stabilizes. -/
theorem common_future_of_guarded_parabolic_limits
    {x : 𝓜} {L : ℝ≥0∞} {T : ℝ} (hL : 0 < L)
    (hT : 𝓢.time x < T) (hI : I ⊆ Iio T) (hadmit : Ioo (𝓢.time x) T ⊆ I)
    (a : {r : ℝ // 0 < r ∧ ENNReal.ofReal r < L} → ℝ)
    (ha : ∀ r, a r ∈ Ioc 0 (r.val ^ 2))
    (hu : ∀ r, 𝓢.IsOpenUnscathed x r.val (r.val ^ 2) (a r))
    (hd : ∀ r, a r < r.val ^ 2 → 𝓢.time x + a r < T →
      ∀ z ∈ 𝓢.openParabolicNbhd x r.val (r.val ^ 2) (a r),
        𝓢.time x + a r ∉ 𝓢.survivalTimes z) :
    let Tstar := sSup (range (fun r => min (a r) (T - 𝓢.time x)))
    Tstar ∈ Ioc 0 (T - 𝓢.time x) ∧ ENNReal.ofReal Tstar ≤ L ^ (2 : ℕ) ∧
      ∀ r, min (a r) (T - 𝓢.time x) = min (r.val ^ 2) Tstar ∧
        𝓢.openParabolicNbhd x r.val (r.val ^ 2) (min (r.val ^ 2) Tstar) =
          𝓢.openParabolicNbhd x r.val (r.val ^ 2) (a r) ∧
        𝓢.IsOpenUnscathed x r.val (r.val ^ 2) (min (r.val ^ 2) Tstar) ∧
        (Tstar < r.val ^ 2 → 𝓢.time x + Tstar < T →
          ∀ z ∈ 𝓢.openParabolicNbhd x r.val (r.val ^ 2) (min (r.val ^ 2) Tstar),
            𝓢.time x + Tstar ∉ 𝓢.survivalTimes z) := by
  intro Tstar
  let R := {r : ℝ // 0 < r ∧ ENNReal.ofReal r < L}
  let f : R → ℝ := fun r => min (a r) (T - 𝓢.time x)
  obtain ⟨r₀, _, hr₀, hr₀L⟩ := ENNReal.lt_iff_exists_real_btwn.mp hL
  let r0 : R := ⟨r₀, ENNReal.ofReal_pos.mp hr₀, hr₀L⟩
  have hne : (range f).Nonempty := ⟨f r0, r0, rfl⟩
  have hbdd : BddAbove (range f) := ⟨T - 𝓢.time x, by rintro _ ⟨r, rfl⟩; exact min_le_right _ _⟩
  have hcap : Tstar ≤ T - 𝓢.time x :=
    csSup_le hne (by rintro _ ⟨r, rfl⟩; exact min_le_right _ _)
  have hpos : 0 < Tstar :=
    (lt_min (ha r0).1 (sub_pos.mpr hT)).trans_le (le_csSup hbdd ⟨r0, rfl⟩)
  have hco (r s : R) (hrs : r ≤ s) : f r = min (r.val ^ 2) (f s) :=
    capped_future_eq_min_of_guarded_center_death r.2.1 s.2.1
      (sq_pos_of_pos r.2.1) (sq_pos_of_pos s.2.1) (ha r) (ha s)
      (by have h := r.2.1; change r.val ≤ s.val at hrs; nlinarith) hadmit (hu r) (hu s)
      (fun hlt hend => hd r hlt hend x
        (mem_openParabolicNbhd_self r.2.1 (sq_pos_of_pos r.2.1) (ha r).1))
      (fun hlt hend => hd s hlt hend x
        (mem_openParabolicNbhd_self s.2.1 (sq_pos_of_pos s.2.1) (ha s).1))
  have heq (r : R) : f r = min (r.val ^ 2) Tstar :=
    Function.eq_min_csSup_range_of_compatible f (fun r => r.val ^ 2) hbdd hco r
  refine ⟨⟨hpos, hcap⟩, ?_, fun r => ⟨heq r, ?_, ?_, ?_⟩⟩
  · by_cases htop : L ^ (2 : ℕ) = ∞
    · rw [htop]; exact le_top
    · apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
      apply csSup_le hne
      rintro _ ⟨r, rfl⟩
      apply (ENNReal.ofReal_le_iff_le_toReal htop).mp
      calc
        ENNReal.ofReal (f r) ≤ ENNReal.ofReal (r.val ^ 2) :=
          ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (ha r).2)
        _ = (ENNReal.ofReal r.val) ^ 2 := ENNReal.ofReal_pow r.2.1.le 2
        _ ≤ L ^ 2 := pow_le_pow_left' r.2.2.le 2
  · rw [← heq r]
    exact 𝓢.openParabolicNbhd_min_future_of_time_lt hI x r.val (r.val ^ 2) (a r)
  · rw [← heq r]
    exact (hu r).mono_right (min_le_left _ _)
  · intro hlt hend z hz
    have hmin : min (a r) (T - 𝓢.time x) = Tstar :=
      (heq r).trans (min_eq_right hlt.le)
    have haeq : a r = Tstar := by
      rcases le_total (a r) (T - 𝓢.time x) with h | h
      · simpa only [min_eq_left h] using hmin
      · rw [min_eq_right h] at hmin
        exfalso
        linarith
    have hsets : 𝓢.openParabolicNbhd x r.val (r.val ^ 2) (min (r.val ^ 2) Tstar) =
        𝓢.openParabolicNbhd x r.val (r.val ^ 2) (a r) := by
      rw [min_eq_right hlt.le, haeq]
    have hh := hd r (haeq.trans_lt hlt) (by simpa only [haeq] using hend) z (hsets ▸ hz)
    simpa only [haeq] using hh
end RicciFlow.Geometry.RicciFlowSpacetime
