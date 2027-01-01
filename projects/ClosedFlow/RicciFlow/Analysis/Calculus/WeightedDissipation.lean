/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.NonnegativeDerivative
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Weighted dissipation without an initial energy value

An integrable nonnegative antitone function has zero linearly weighted left
trace. Exponential reweighting extends this to an actual differentiable energy
with dissipation bounded below by a multiple of that energy. The resulting
weighted dissipation is automatically integrable and gives the exact reverse
endpoint identity, without unweighted dissipation integrability.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

/-- An integrable nonnegative decreasing function has zero linearly weighted left trace. -/
theorem AntitoneOn.tendsto_sub_mul_at_left_of_intervalIntegrable
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Ioo a b)) (hf : IntervalIntegrable f volume a b)
    (h0 : ∀ r ∈ Ioo a b, 0 ≤ f r) :
    Tendsto (fun r => (r-a) * f r) (𝓝[>] a) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] a) (𝓝[uIcc a b] a) := by
    simpa only [uIcc_of_le hab.le] using
      (tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, Icc_mem_nhdsGT hab⟩ :
        Tendsto (fun r : ℝ => r) (𝓝[>] a) (𝓝[Icc a b] a))
  have hp : Tendsto (fun r => ∫ u in a..r, f u) (𝓝[>] a) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same, Function.comp_def] using
      ((intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc)
        a left_mem_uIcc).tendsto.comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
  · filter_upwards [Ioo_mem_nhdsGT hab] with r hr
    exact mul_nonneg (sub_nonneg.mpr hr.1.le) (h0 r hr)
  · filter_upwards [Ioo_mem_nhdsGT hab] with r hr
    have hfr : IntervalIntegrable f volume a r := hf.mono_set (by
      simpa only [uIcc_of_le hr.1.le, uIcc_of_le hab.le] using
        Icc_subset_Icc le_rfl hr.2.le)
    calc
      (r-a) * f r = ∫ u in a..r, f r := by simp [intervalIntegral.integral_const]
      _ ≤ ∫ u in a..r, f u :=
        intervalIntegral.integral_mono_on_of_le_Ioo hr.1.le intervalIntegrable_const hfr
          (fun u hu => hanti ⟨hu.1, hu.2.trans hr.2⟩ hr hu.2.le)

namespace intervalIntegral

private theorem tendsto_weighted_trace
    {a b C : ℝ} (hab : a < b) {A D : ℝ → ℝ}
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt A (-D r) r)
    (h0 : ∀ r ∈ Ioo a b, 0 ≤ A r)
    (hi : IntervalIntegrable A volume a b)
    (hD : ∀ r ∈ Ioo a b, -C * A r ≤ D r) :
    Tendsto (fun r => (r-a) * A r) (𝓝[>] a) (𝓝 0) := by
  let Q : ℝ → ℝ := fun r => Real.exp (-C*r) * A r
  have hdQ (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt Q (Real.exp (-C*r) * (-D r - C*A r)) r := by
    convert! ((((hasDerivAt_id r).const_mul (-C)).exp).mul (hderiv r hr)) using 1
    simp only [id_eq, mul_one]
    ring
  have hQc : ContinuousOn Q (Ioo a b) := fun r hr => (hdQ r hr).continuousAt.continuousWithinAt
  have hanti : AntitoneOn Q (Ioo a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo a b) hQc
    · rw [interior_Ioo]
      exact fun r hr => (hdQ r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioo] at hr
      rw [(hdQ r hr).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hD r hr])
  have hQi : IntervalIntegrable Q volume a b :=
    hi.continuousOn_mul (by fun_prop : Continuous fun r : ℝ => Real.exp (-C*r)).continuousOn
  have hQt := hanti.tendsto_sub_mul_at_left_of_intervalIntegrable hab hQi
    (fun r hr => mul_nonneg (Real.exp_pos _).le (h0 r hr))
  have he : Tendsto (fun r : ℝ => Real.exp (C*r)) (𝓝[>] a) (𝓝 (Real.exp (C*a))) :=
    (by fun_prop : Continuous fun r : ℝ => Real.exp (C*r)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have ht := hQt.mul he
  simp only [zero_mul] at ht
  apply ht.congr'
  exact Eventually.of_forall fun r => by
    dsimp only [Q]
    rw [show (r-a) * (Real.exp (-C*r) * A r) * Real.exp (C*r) =
      (r-a) * A r * (Real.exp (-C*r) * Real.exp (C*r)) by ring,
      ← Real.exp_add]
    simp

/-- An integrable nonnegative energy with an actual lower dissipation bound has
zero weighted initial trace and an integrable exact reverse weighted deficit. -/
theorem weighted_dissipation_of_integrable
    {a b C L : ℝ} (hab : a < b) {A D : ℝ → ℝ}
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt A (-D r) r)
    (h0 : ∀ r ∈ Ioo a b, 0 ≤ A r)
    (hi : IntervalIntegrable A volume a b)
    (hD : ∀ r ∈ Ioo a b, -C * A r ≤ D r)
    (hterminal : Tendsto A (𝓝[<] b) (𝓝 L)) :
    Tendsto (fun r => (r-a) * A r) (𝓝[>] a) (𝓝 0) ∧
    IntervalIntegrable (fun r => (r-a) * D r) volume a b ∧
    (∫ r in a..b, (r-a) * D r) = (∫ r in a..b, A r) - (b-a)*L := by
  have htrace := tendsto_weighted_trace hab hderiv h0 hi hD
  let W : ℝ → ℝ := fun r => (r-a)*A r
  have hWi : IntervalIntegrable W volume a b :=
    hi.continuousOn_mul (continuous_id.sub continuous_const).continuousOn
  have hAc : ContinuousOn A (Ioo a b) := fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  have hWc : ContinuousOn W (Ioo a b) :=
    (continuous_id.sub continuous_const).continuousOn.mul hAc
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) : uIcc a r ⊆ uIcc a b := by
    simpa only [uIcc_of_le hr.1.le, uIcc_of_le hab.le] using Icc_subset_Icc le_rfl hr.2.le
  let F : ℝ → ℝ := fun r => (r-a)*A r - (∫ u in a..r, A u) - C*(∫ u in a..r, W u)
  have hFd (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt F (-(r-a)*(D r + C*A r)) r := by
    have hpA := integral_hasDerivAt_right (hi.mono_set (hsub r hr))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hAc r hr)
      (hAc.continuousAt (isOpen_Ioo.mem_nhds hr))
    have hpW := integral_hasDerivAt_right (hWi.mono_set (hsub r hr))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hWc r hr)
      (hWc.continuousAt (isOpen_Ioo.mem_nhds hr))
    convert! (((((hasDerivAt_id r).sub_const a).mul (hderiv r hr)).sub hpA).sub
      (hpW.const_mul C)) using 1
    dsimp only [W]
    simp only [id_eq, one_mul]
    ring
  have ha : Tendsto (fun r : ℝ => r) (𝓝[>] a) (𝓝[uIcc a b] a) := by
    simpa only [uIcc_of_le hab.le] using
      (tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, Icc_mem_nhdsGT hab⟩ :
        Tendsto (fun r : ℝ => r) (𝓝[>] a) (𝓝[Icc a b] a))
  have hb : Tendsto (fun r : ℝ => r) (𝓝[<] b) (𝓝[uIcc a b] b) := by
    simpa only [uIcc_of_le hab.le] using
      (tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, Icc_mem_nhdsLT hab⟩ :
        Tendsto (fun r : ℝ => r) (𝓝[<] b) (𝓝[Icc a b] b))
  have hP (f : ℝ → ℝ) (hfi : IntervalIntegrable f volume a b) {c : ℝ}
      (hc : c ∈ uIcc a b) {l : Filter ℝ}
      (ht : Tendsto (fun r : ℝ => r) l (𝓝[uIcc a b] c)) :
      Tendsto (fun r => ∫ u in a..r, f u) l (𝓝 (∫ u in a..c, f u)) :=
    ((continuousOn_primitive_interval' hfi left_mem_uIcc) c hc).tendsto.comp ht
  have hFa : Tendsto F (𝓝[>] a) (𝓝 0) := by
    have ht := (htrace.sub (hP A hi left_mem_uIcc ha)).sub
      ((tendsto_const_nhds (x := C)).mul (hP W hWi left_mem_uIcc ha))
    simpa only [integral_same, sub_zero, mul_zero] using ht
  have htlin : Tendsto (fun r : ℝ => r-a) (𝓝[<] b) (𝓝 (b-a)) :=
    (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFb : Tendsto F (𝓝[<] b)
      (𝓝 ((b-a)*L - (∫ u in a..b, A u) - C*(∫ u in a..b, W u))) :=
    ((htlin.mul hterminal).sub (hP A hi right_mem_uIcc hb)).sub
      ((tendsto_const_nhds (x := C)).mul (hP W hWi right_mem_uIcc hb))
  have hdneg (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun r => -F r) ((r-a)*(D r+C*A r)) r := by
    convert! (hFd r hr).neg using 1
    ring
  have hR := integrable_and_integral_eq_sub_of_nonneg_hasDerivAt_of_tendsto hab hdneg
    (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1.le) (by linarith [hD r hr])) hFa.neg hFb.neg
  have hiD : IntervalIntegrable (fun r => (r-a)*D r) volume a b := by
    convert! hR.1.sub (hWi.const_mul C) using 1
    funext r
    dsimp only [W]
    ring
  have heq : (∫ r in a..b, (r-a)*(D r+C*A r)) =
      (∫ r in a..b, (r-a)*D r) + C*(∫ r in a..b, W r) := by
    rw [← integral_const_mul, ← integral_add hiD (hWi.const_mul C)]
    congr 1
    funext r
    dsimp only [W]
    ring
  refine ⟨htrace, hiD, ?_⟩
  linarith [hR.2]

end intervalIntegral
