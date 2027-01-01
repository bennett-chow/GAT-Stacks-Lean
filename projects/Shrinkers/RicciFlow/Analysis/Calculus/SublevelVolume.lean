/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.AbsolutelyContinuousMonotonicity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Order.Field

/-! # The four-dimensional sublevel-volume differential identity

These are analytic implications for real sublevel volume and scalar mass
functions. Applying them to a shrinking soliton requires proving absolute
continuity, the flux identity, and the scalar-mass bounds for the actual
geometric integrals. No such geometric hypothesis is supplied by this file.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.Analysis.SublevelVolume

/-- The correction whose derivative has a sign in dimension four. -/
noncomputable def correctedVolume (V S : ℝ → ℝ) (s : ℝ) : ℝ :=
  V s / s ^ 2 - S s / s ^ 3

/-- The four-dimensional flux identity computes the derivative of the
corrected volume at every point where both derivatives exist. -/
theorem hasDerivAt_correctedVolume {V S : ℝ → ℝ} {s v w : ℝ}
    (hV : HasDerivAt V v s) (hS : HasDerivAt S w s) (hs : s ≠ 0)
    (hflux : s * v - w = 2 * V s - S s) :
    HasDerivAt (correctedVolume V S) ((3 - s) * S s / s ^ 4) s := by
  have h := (hV.div ((hasDerivAt_id s).pow 2) (pow_ne_zero 2 hs)).sub
    (hS.div ((hasDerivAt_id s).pow 3) (pow_ne_zero 3 hs))
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    rw [show w = s * v - 2 * V s + S s by linarith]
    field_simp
    ring

/-- Division by the positive height powers preserves absolute continuity on
each compact band. In particular, exceptional levels do not introduce jumps. -/
theorem absolutelyContinuous_correctedVolume {V S : ℝ → ℝ} {a b : ℝ}
    (hV : AbsolutelyContinuousOnInterval V a b)
    (hS : AbsolutelyContinuousOnInterval S a b) (ha : 0 < a) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval (correctedVolume V S) a b := by
  have hinv (n : ℕ) : AbsolutelyContinuousOnInterval (fun s : ℝ => (s ^ n)⁻¹) a b :=
    ((contDiffOn_id.pow n).inv fun s hs => pow_ne_zero n
      (ne_of_gt ((lt_min ha hb).trans_le hs.1))).absolutelyContinuousOnInterval
  unfold correctedVolume
  simpa only [div_eq_mul_inv] using
    (hV.fun_mul (hinv 2)).fun_sub (hS.fun_mul (hinv 3))

private theorem exists_limit_of_two_monotonicities {P : ℝ → ℝ} {b A : ℝ}
    (hpos : ∀ s ∈ Ici b, 0 ≤ P s) (hanti : AntitoneOn P (Ici b))
    (hmono : MonotoneOn (fun s => P s - A / s) (Ici b)) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto P atTop (𝓝 L) ∧
      ∀ s ∈ Ici b, L ≤ P s ∧ P s - A / s ≤ L := by
  let p : ℝ → ℝ := fun s => P (max b s)
  have hp : Antitone p := by
    intro x y hxy
    change P (max b y) ≤ P (max b x)
    exact hanti (le_max_left b x) (le_max_left b y) (max_le_max le_rfl hxy)
  have hp0 : ∀ s, 0 ≤ p s := fun s => hpos _ (le_max_left b s)
  let L : ℝ := ⨅ s, p s
  have hL : Tendsto p atTop (𝓝 L) :=
    tendsto_atTop_ciInf hp ⟨0, by rintro _ ⟨s, rfl⟩; exact hp0 s⟩
  have hPL : Tendsto P atTop (𝓝 L) := hL.congr' (by
    filter_upwards [eventually_ge_atTop b] with s hs
    exact congrArg P (max_eq_right hs))
  have hQL : Tendsto (fun s => P s - A / s) atTop (𝓝 L) := by
    simpa only [sub_zero, id_eq] using hPL.sub (tendsto_id.const_div_atTop A)
  refine ⟨L, le_ciInf hp0, hPL, ?_⟩
  intro s hs
  constructor
  · simpa only [p, max_eq_right (show b ≤ s from hs)] using hp.le_of_tendsto hL s
  · exact ge_of_tendsto hQL (by
      filter_upwards [eventually_ge_atTop s] with t ht
      exact hmono hs (hs.trans ht) ht)

/-- Scalar mass growing at most linearly, together with the actual
four-dimensional flux equation, gives a quadratic leading term and a linear
error. Absolute continuity on every compact band retains every height in
the conclusion, even though the differential equation holds only a.e. -/
theorem exists_quadratic_asymptote_of_flux {V S : ℝ → ℝ} {b A : ℝ}
    (hb : 3 < b)
    (hV : ∀ a c, b ≤ a → a ≤ c → AbsolutelyContinuousOnInterval V a c)
    (hS : ∀ a c, b ≤ a → a ≤ c → AbsolutelyContinuousOnInterval S a c)
    (hS0 : ∀ s, b ≤ s → 0 ≤ S s)
    (hSV : ∀ s, b ≤ s → S s ≤ 2 * V s)
    (hSA : ∀ s, b ≤ s → S s ≤ A * s)
    (hflux : ∀ᵐ s, b ≤ s → s * deriv V s - deriv S s = 2 * V s - S s) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun s => V s / s ^ 2) atTop (𝓝 L) ∧
      ∀ s, b ≤ s → 0 ≤ V s - L * s ^ 2 ∧ V s - L * s ^ 2 ≤ A * (s + 1) := by
  let P := correctedVolume V S
  have hb0 : 0 < b := by linarith
  have hP0 : ∀ s ∈ Ici b, 0 ≤ P s := by
    intro s hs
    have hs0 : 0 < s := hb0.trans_le hs
    have hv : 0 ≤ V s := by linarith [hS0 s hs, hSV s hs]
    have he : P s = (s * V s - S s) / s ^ 3 := by
      dsimp [P, correctedVolume]
      field_simp
    rw [he]
    have hs2 : 0 ≤ s - 2 := by linarith [show b ≤ s from hs]
    exact div_nonneg (by nlinarith [hSV s hs, mul_nonneg hs2 hv])
      (le_of_lt (pow_pos hs0 3))
  have hmon : AntitoneOn P (Ici b) ∧
      MonotoneOn (fun s => P s - A / s) (Ici b) := by
    have hband (a c : ℝ) (ha : b ≤ a) (hac : a ≤ c) :
        AntitoneOn P (uIcc a c) ∧
          MonotoneOn (fun s => P s - A / s) (uIcc a c) := by
      have ha0 : 0 < a := hb0.trans_le ha
      have hc0 : 0 < c := ha0.trans_le hac
      have hVac := hV a c ha hac
      have hSac := hS a c ha hac
      have hPac := absolutelyContinuous_correctedVolume hVac hSac ha0 hc0
      have hder : ∀ᵐ s, s ∈ uIcc a c →
          HasDerivAt P ((3 - s) * S s / s ^ 4) s := by
        filter_upwards [hVac.ae_differentiableAt, hSac.ae_differentiableAt, hflux]
          with s hv hs hf hmem
        have hs0 : 0 < s := by
          rw [uIcc_of_le hac] at hmem
          exact ha0.trans_le hmem.1
        apply hasDerivAt_correctedVolume (hv hmem).hasDerivAt (hs hmem).hasDerivAt hs0.ne'
        apply hf
        rw [uIcc_of_le hac] at hmem
        exact ha.trans hmem.1
      have hAc : AbsolutelyContinuousOnInterval (fun s : ℝ => A / s) a c :=
        (contDiffOn_const.div contDiffOn_id fun s hs =>
          ne_of_gt ((lt_min ha0 hc0).trans_le hs.1)).absolutelyContinuousOnInterval
      constructor
      · apply hPac.antitoneOn_of_deriv_nonpos_ae
        filter_upwards [hder] with s hs hmem
        rw [(hs hmem).deriv]
        have hbs : b ≤ s := by
          rw [uIcc_of_le hac] at hmem
          exact ha.trans hmem.1
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hS0 s hbs)) (by positivity)
      · apply (hPac.fun_sub hAc).monotoneOn_of_deriv_nonneg_ae
        filter_upwards [hder] with s hs hmem
        have hbs : b ≤ s := by
          rw [uIcc_of_le hac] at hmem
          exact ha.trans hmem.1
        have hs0 : 0 < s := hb0.trans_le hbs
        have hdA := (hasDerivAt_const s A).div (hasDerivAt_id s) hs0.ne'
        change 0 ≤ deriv (P - ((fun _ : ℝ => A) / id)) s
        rw [((hs hmem).sub hdA).deriv]
        simp only [id_eq]
        have hcalc : (3 - s) * S s / s ^ 4 - (0 * s - A * 1) / s ^ 2 =
            (3 * S s + s * (A * s - S s)) / s ^ 4 := by
          field_simp
          ring
        rw [hcalc]
        exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (hS0 s hbs))
          (mul_nonneg hs0.le (sub_nonneg.mpr (hSA s hbs)))) (by positivity)
    constructor
    · intro a ha c _ hac
      exact (hband a c ha hac).1 (left_mem_uIcc) (right_mem_uIcc) hac
    · intro a ha c _ hac
      exact (hband a c ha hac).2 (left_mem_uIcc) (right_mem_uIcc) hac
  obtain ⟨L, hL0, hPL, hbounds⟩ := exists_limit_of_two_monotonicities hP0 hmon.1 hmon.2
  have hrem : ∀ s, b ≤ s →
      0 ≤ V s - L * s ^ 2 ∧ V s - L * s ^ 2 ≤ A * (s + 1) := by
    intro s hs
    have hs0 : 0 < s := hb0.trans_le hs
    obtain ⟨hlo, hup⟩ := hbounds s hs
    have he : V s - L * s ^ 2 = (P s - L) * s ^ 2 + S s / s := by
      dsimp [P, correctedVolume]
      field_simp
      ring
    rw [he]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (sq_nonneg s))
        (div_nonneg (hS0 s hs) hs0.le)
    · calc
        _ ≤ (A / s) * s ^ 2 + A := add_le_add
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s))
          ((div_le_iff₀ hs0).mpr (hSA s hs))
        _ = A * (s + 1) := by field_simp
  have hSlimit : Tendsto (fun s => S s / s ^ 3) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop A)
    · filter_upwards [eventually_ge_atTop b] with s hs
      exact div_nonneg (hS0 s hs) (le_of_lt (pow_pos (hb0.trans_le hs) 3))
    · filter_upwards [eventually_ge_atTop b] with s hs
      have hs0 : 0 < s := hb0.trans_le hs
      calc
        S s / s ^ 3 ≤ (A * s) / s ^ 3 :=
          div_le_div_of_nonneg_right (hSA s hs) (le_of_lt (pow_pos hs0 3))
        _ = A / s ^ 2 := by field_simp
  refine ⟨L, hL0, ?_, hrem⟩
  convert hPL.add hSlimit using 1
  · ext s
    dsimp [P, correctedVolume]
    ring
  · simp

end RicciFlow.Analysis.SublevelVolume
