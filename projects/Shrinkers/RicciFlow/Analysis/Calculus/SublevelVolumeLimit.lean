/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SublevelVolume

/-! # The sublevel-volume limit without a linear scalar-mass bound -/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.Analysis.SublevelVolume

/-- The corrected volume decreases above height three using only positivity
of scalar mass and the flux equation. -/
theorem antitoneOn_correctedVolume_of_flux {V S : ℝ → ℝ} {b : ℝ} (hb : 3 < b)
    (hV : ∀ a c, b ≤ a → a ≤ c → AbsolutelyContinuousOnInterval V a c)
    (hS : ∀ a c, b ≤ a → a ≤ c → AbsolutelyContinuousOnInterval S a c)
    (hS0 : ∀ s, b ≤ s → 0 ≤ S s)
    (hflux : ∀ᵐ s, b ≤ s → s * deriv V s - deriv S s = 2 * V s - S s) :
    AntitoneOn (correctedVolume V S) (Ici b) := by
  intro a ha c _ hac
  have ha0 : 0 < a := by linarith [show b ≤ a from ha]
  have hc0 : 0 < c := ha0.trans_le hac
  have hVac := hV a c ha hac
  have hSac := hS a c ha hac
  have hPac := absolutelyContinuous_correctedVolume hVac hSac ha0 hc0
  have hanti : AntitoneOn (correctedVolume V S) (uIcc a c) := by
    apply hPac.antitoneOn_of_deriv_nonpos_ae
    filter_upwards [hVac.ae_differentiableAt, hSac.ae_differentiableAt, hflux]
      with s hv hs hf hmem
    have hbs : b ≤ s := by
      rw [uIcc_of_le hac] at hmem
      exact ha.trans hmem.1
    have hs0 : 0 < s := by linarith
    rw [(hasDerivAt_correctedVolume (hv hmem).hasDerivAt (hs hmem).hasDerivAt
      hs0.ne' (hf hbs)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hS0 s hbs)) (by positivity)
  exact hanti left_mem_uIcc right_mem_uIcc hac

/-- The dimensional bound `S ≤ 2 V` suffices for existence of the quadratic
sublevel-volume limit. No growth bound of the form `S(s) ≤ A s` is required. -/
theorem exists_quadratic_limit_of_flux {V S : ℝ → ℝ} {b : ℝ} (hb : 4 < b)
    (hV : ∀ a c, b ≤ a → a ≤ c → AbsolutelyContinuousOnInterval V a c)
    (hS : ∀ a c, b ≤ a → a ≤ c → AbsolutelyContinuousOnInterval S a c)
    (hS0 : ∀ s, b ≤ s → 0 ≤ S s)
    (hSV : ∀ s, b ≤ s → S s ≤ 2 * V s)
    (hflux : ∀ᵐ s, b ≤ s → s * deriv V s - deriv S s = 2 * V s - S s) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun s => V s / s ^ 2) atTop (𝓝 L) := by
  let P := correctedVolume V S
  have hb0 : 0 < b := by linarith
  have hanti := antitoneOn_correctedVolume_of_flux (by linarith : 3 < b) hV hS hS0 hflux
  have hbounds (s : ℝ) (hs : b ≤ s) : 0 ≤ P s ∧ V s / s ^ 2 ≤ 2 * P s := by
    have hs0 : 0 < s := hb0.trans_le hs
    have hv0 : 0 ≤ V s := by linarith [hS0 s hs, hSV s hs]
    have hu0 : 0 ≤ V s / s ^ 2 := div_nonneg hv0 (sq_nonneg s)
    have hfrac : (2 : ℝ) / s ≤ 1 / 2 := (div_le_iff₀ hs0).mpr (by linarith)
    have hcorr : S s / s ^ 3 ≤ (1 / 2) * (V s / s ^ 2) := calc
      S s / s ^ 3 ≤ (2 * V s) / s ^ 3 :=
        div_le_div_of_nonneg_right (hSV s hs) (by positivity)
      _ = (2 / s) * (V s / s ^ 2) := by field_simp
      _ ≤ (1 / 2) * (V s / s ^ 2) := mul_le_mul_of_nonneg_right hfrac hu0
    dsimp [P, correctedVolume]
    constructor <;> linarith
  let p : ℝ → ℝ := fun s => P (max b s)
  have hp : Antitone p := by
    intro x y hxy
    exact hanti (le_max_left b x) (le_max_left b y) (max_le_max le_rfl hxy)
  have hp0 : ∀ s, 0 ≤ p s := fun s => (hbounds _ (le_max_left b s)).1
  let L := ⨅ s, p s
  have hPL : Tendsto P atTop (𝓝 L) := by
    have hh : Tendsto p atTop (𝓝 L) :=
      tendsto_atTop_ciInf hp ⟨0, by rintro _ ⟨s, rfl⟩; exact hp0 s⟩
    apply hh.congr'
    filter_upwards [eventually_ge_atTop b] with s hs
    exact congrArg P (max_eq_right hs)
  have hSlimit : Tendsto (fun s => S s / s ^ 3) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_id.const_div_atTop (4 * P b))
    · filter_upwards [eventually_ge_atTop b] with s hs
      exact div_nonneg (hS0 s hs) (le_of_lt (pow_pos (hb0.trans_le hs) 3))
    · filter_upwards [eventually_ge_atTop b] with s hs
      have hs0 : 0 < s := hb0.trans_le hs
      have hUP : V s / s ^ 2 ≤ 2 * P b :=
        (hbounds s hs).2.trans
          (mul_le_mul_of_nonneg_left (hanti (show b ∈ Ici b by simp) hs hs) (by norm_num))
      calc
        S s / s ^ 3 ≤ (2 * V s) / s ^ 3 :=
          div_le_div_of_nonneg_right (hSV s hs) (by positivity)
        _ = (2 * (V s / s ^ 2)) / s := by field_simp
        _ ≤ (2 * (2 * P b)) / s := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hUP (by norm_num)) hs0.le
        _ = (4 * P b) / s := by ring
  refine ⟨L, le_ciInf hp0, ?_⟩
  convert hPL.add hSlimit using 1
  · ext s
    dsimp [P, correctedVolume]
    ring
  · simp

end RicciFlow.Analysis.SublevelVolume
