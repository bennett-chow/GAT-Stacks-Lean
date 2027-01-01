/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassEnergy
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.SmallTime
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Compactness.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Support

/-!
# Initial energy for a positive moving mass

The actual dual endpoint determines the scalar energy at the initial time,
without a coercive or invertible mass operator.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private lemma continuous_nonneg_of_ae {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (ha : ∀ᵐ t ∂timeMeasure T, 0 ≤ f t) :
    ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ f t := by
  have he : f =ᵐ[timeMeasure T] fun t => max 0 (f t) := by
    filter_upwards [ha] with t ht
    exact (max_eq_right ht).symm
  have h := Measure.eqOn_Icc_of_ae_eq volume hT.ne he hf (by fun_prop)
  intro t ht
  rw [h ht]
  exact le_max_left _ _

private lemma average_tendsto {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (fun t => t⁻¹ * ∫ s in 0..t, f s) (𝓝[>] 0) (𝓝 (f 0)) := by
  let F := fun t => f (projIcc 0 T hT.le t)
  have hF : Continuous F := hf.comp_continuous
    ((continuous_projIcc (h := hT.le)).subtype_val) (fun t => (projIcc 0 T hT.le t).property)
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 0)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hl : Tendsto (fun t => t⁻¹ * ∫ s in 0..t, F s) (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa only [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
      F, projIcc_left] using hd.tendsto_slope_zero_right
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) T := by
    rw [uIcc_of_le ht.1.le] at hs
    exact ⟨hs.1, hs.2.trans ht.2.le⟩
  simp only [F, projIcc_of_mem hT.le hs']

private lemma small_time_sq_tendsto {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) (U : timeL2 X T) :
    Tendsto (fun t => ∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hi : IntegrableOn (fun s => ‖U s‖ ^ 2) (Icc (0 : ℝ) T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hc := intervalIntegral.continuousOn_primitive_Icc hi
  have h0 := hc 0 (left_mem_Icc.mpr hT.le)
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
    apply le_inf nhdsWithin_le_nhds
    exact le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self)
  simpa using h0.tendsto.mono_left hsub

private lemma norm_integral_small {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (U : timeL2 X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in Icc (0 : ℝ) t, ‖U s‖) ≤
      Real.sqrt t * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) := by
  have hμ : timeMeasure t ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
  have hm : MemLp (fun s => ‖U s‖) 2 (timeMeasure t) := (Lp.memLp U).norm.mono_measure hμ
  let z : timeL2 ℝ t := hm.toLp _
  have hz : z =ᵐ[timeMeasure t] fun s => ‖U s‖ := hm.coeFn_toLp
  calc
    (∫ s in Icc (0 : ℝ) t, ‖U s‖) = ∫ s in Icc (0 : ℝ) t, ‖z s‖ := by
      apply integral_congr_ae
      filter_upwards [hz] with s hs
      rw [hs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt t * ‖z‖ := integral_norm_le z
    _ = _ := by
      rw [norm_eq_sqrt_integral]
      congr 2
      apply integral_congr_ae
      filter_upwards [hz] with s hs
      rw [hs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

private lemma average_bound {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (U : timeL2 X T) {f : ℝ → ℝ} (hf : Integrable f (timeMeasure T))
    {a C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ᵐ s ∂timeMeasure T,
      f s ≤ a + C * Real.sqrt s * ‖U s‖ + D * s * ‖U s‖ ^ 2)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    t⁻¹ * (∫ s in 0..t, f s) ≤
      a + C * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) +
        D * (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) := by
  have hμ : timeMeasure t ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
  have hu : MemLp (fun s => U s) 2 (timeMeasure t) := (Lp.memLp U).mono_measure hμ
  have hn : Integrable (fun s => ‖U s‖) (timeMeasure t) := hu.norm.integrable (by norm_num)
  have hs : Integrable (fun s => ‖U s‖ ^ 2) (timeMeasure t) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hbound : (∫ s in Icc (0 : ℝ) t, f s) ≤
      ∫ s in Icc (0 : ℝ) t, a + C * Real.sqrt t * ‖U s‖ + D * t * ‖U s‖ ^ 2 := by
    apply integral_mono_ae (hf.mono_measure hμ)
      (((integrable_const a).add (hn.const_mul (C * Real.sqrt t))).add (hs.const_mul (D*t)))
    filter_upwards [ae_mono hμ hb, ae_restrict_mem measurableSet_Icc] with s hbs hst
    apply hbs.trans
    dsimp only [Pi.add_apply]
    gcongr <;> exact hst.2
  have hsplit : (∫ s in Icc (0 : ℝ) t,
      a + C * Real.sqrt t * ‖U s‖ + D * t * ‖U s‖ ^ 2) =
      t * a + C * Real.sqrt t * (∫ s in Icc (0 : ℝ) t, ‖U s‖) +
        D * t * (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) := by
    have h1 := integral_add (μ := timeMeasure t)
      ((integrable_const a).add (hn.const_mul (C * Real.sqrt t))) (hs.const_mul (D*t))
    have h2 := integral_add (μ := timeMeasure t) (integrable_const a)
      (hn.const_mul (C * Real.sqrt t))
    simp only [Pi.add_apply] at h1 h2
    change (∫ s, a + C * Real.sqrt t * ‖U s‖ + D * t * ‖U s‖ ^ 2 ∂timeMeasure t) = _
    rw [h1, h2, integral_const_mul, integral_const_mul]
    simp only [integral_const, timeMeasure, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.1.le, smul_eq_mul]
  rw [hsplit] at hbound
  have hnorm := norm_integral_small U ⟨ht.1.le,ht.2⟩
  have hfinal : (∫ s in Icc (0 : ℝ) t, f s) ≤
      t * a + C * Real.sqrt t * (Real.sqrt t * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) +
        D * t * (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) := by
    apply hbound.trans
    gcongr
  rw [intervalIntegral.integral_of_le ht.1.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  apply (mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr ht.1.le)).trans_eq
  have hsq := Real.mul_self_sqrt ht.1.le
  have he : C * Real.sqrt t *
      (Real.sqrt t * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) =
      t * (C * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) := by
    calc
      _ = (Real.sqrt t * Real.sqrt t) *
          (C * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) := by ring
      _ = _ := by rw [hsq]
  rw [he]
  field_simp [ht.1.ne']

private lemma initial_le_of_bound {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) (U : timeL2 X T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) {a C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ᵐ s ∂timeMeasure T,
      f s ≤ a + C * Real.sqrt s * ‖U s‖ + D * s * ‖U s‖ ^ 2) : f 0 ≤ a := by
  have hH := small_time_sq_tendsto hT U
  have hr : Tendsto (fun t => a + C * Real.sqrt (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2) +
      D * (∫ s in Icc (0 : ℝ) t, ‖U s‖ ^ 2)) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hH.sqrt)).add
      (tendsto_const_nhds.mul hH)
  apply le_of_tendsto_of_tendsto (average_tendsto hT hf) hr
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  exact average_bound U (hf.integrableOn_Icc) hC hD hb ⟨ht.1,ht.2.le⟩


private lemma quadratic_nonneg {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (B : L →L[ℝ] L →L[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, 0 ≤ B x x) (x y : L) : 0 ≤ B x x - 2 * B x y + B y y := by
  have h := hp (x-y)
  simp only [map_sub, sub_apply] at h
  rw [hs y x] at h
  linarith

private lemma initial_ge {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {T : ℝ} (hT : 0 < T)
    (i : X →L[ℝ] L) (hi : DenseRange i)
    (J : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J)
    (hsym : ∀ t x y, J t x y = J t y x) (hpos : ∀ t x, 0 ≤ J t x x)
    (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i)
    (f₀ : L) (hp₀ : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ f₀).comp i)
    (E : ℝ → ℝ) (hE : ContinuousOn E (Icc 0 T))
    (hEa : E =ᵐ[timeMeasure T] fun t => J (projIcc 0 T hT.le t) (i (U t)) (i (U t))) :
    J ⟨0, le_rfl, hT.le⟩ f₀ f₀ ≤ E 0 := by
  let J₀ := J ⟨0, le_rfl, hT.le⟩
  have hx (x : X) : 0 ≤ E 0 - 2 * J₀ f₀ (i x) + J₀ (i x) (i x) := by
    have hc : ContinuousOn (fun t => E t - 2 * p.toFun t x +
        J (projIcc 0 T hT.le t) (i x) (i x)) (Icc 0 T) := by
      exact (hE.sub (continuousOn_const.mul
        (p.continuousOn_toFun.clm_apply continuousOn_const))).add
        (((hJ.comp (continuous_projIcc (h := hT.le))).continuousOn.clm_apply
          continuousOn_const).clm_apply continuousOn_const)
    have ha : ∀ᵐ t ∂timeMeasure T, 0 ≤ E t - 2 * p.toFun t x +
        J (projIcc 0 T hT.le t) (i x) (i x) := by
      filter_upwards [hp, hEa] with t hpt het
      rw [hpt, het]
      exact quadratic_nonneg _ (hsym _) (hpos _) (i (U t)) (i x)
    have h := continuous_nonneg_of_ae hT hc ha 0 ⟨le_rfl,hT.le⟩
    simpa only [hp₀, ContinuousLinearMap.comp_apply, projIcc_left, J₀] using h
  have hf : 0 ≤ E 0 - 2 * J₀ f₀ f₀ + J₀ f₀ f₀ :=
    hi.induction_on (p := fun y => 0 ≤ E 0 - 2 * J₀ f₀ y + J₀ y y) f₀
      (isClosed_le continuous_const (by fun_prop)) hx
  linarith

private lemma moving_mass_lipschitz {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ) (hR : Continuous R)
    (hd : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r)) (R ⟨t, ht⟩) (Icc 0 T) t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : Icc (0 : ℝ) T,
      ‖J t-J ⟨0,le_rfl,hT.le⟩‖ ≤ B * t := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  let C := max B 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro t
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => by simpa only [projIcc_of_mem hT.le hs] using hd s hs)
    (fun s hs => (hB (projIcc 0 T hT.le s) (mem_univ _)).trans (le_max_left B 0))
    (convex_Icc (0 : ℝ) T) (left_mem_Icc.mpr hT.le) t.property
  simpa only [projIcc_left, projIcc_of_mem hT.le t.property, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg t.property.1] using hm

/-- A positive symmetric moving mass has the initial scalar energy prescribed by
its actual native dual trace. The mass may have a nontrivial kernel. -/
theorem moving_mass_energy_initial
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : Continuous R)
    (hsym : ∀ t x y, J t x y = J t y x)
    (hpos : ∀ t x, 0 ≤ J t x x)
    (hd : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r)) (R ⟨t, ht⟩) (Icc 0 T) t)
    (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i))
    (f₀ : L)
    (hp₀ : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ f₀).comp i)
    (E : ℝ → ℝ) (hE : ContinuousOn E (Icc 0 T))
    (hEa : E =ᵐ[timeMeasure T]
      (fun t => J (projIcc 0 T hT.le t) (i (U t)) (i (U t)))) :
    E 0 = J ⟨0, le_rfl, hT.le⟩ f₀ f₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t := by
  have hnonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t := by
    apply continuous_nonneg_of_ae hT hE
    filter_upwards [hEa] with t ht
    rw [ht]
    exact hpos _ _
  refine ⟨le_antisymm ?_ (initial_ge hT i hi J hJ hsym hpos U p hp f₀ hp₀ E hE hEa), hnonneg⟩
  obtain ⟨B,hB,hJB⟩ := moving_mass_lipschitz hT J R hR hd
  apply initial_le_of_bound hT U hE (C := 2 * ‖p.deriv‖) (D := B * ‖i‖ ^ 2)
    (mul_nonneg (by norm_num) (norm_nonneg _)) (mul_nonneg hB (sq_nonneg _))
  filter_upwards [hp, hEa, ae_restrict_mem measurableSet_Icc] with t hpt het ht
  let v := i (U t)
  let Jt := J (projIcc 0 T hT.le t)
  let J₀ := J ⟨0,le_rfl,hT.le⟩
  have hq := quadratic_nonneg J₀ (hsym _) (hpos _) v f₀
  have hpu : p.toFun t (U t) = E t := by
    rw [hpt, het]; rfl
  have hpz : p.toFun 0 (U t) = J₀ f₀ v := by
    rw [hp₀]; rfl
  have hpest : p.toFun t (U t) - p.toFun 0 (U t) ≤
      ‖p.deriv‖ * Real.sqrt t * ‖U t‖ := by
    calc
      _ ≤ ‖(p.toFun t - p.toFun 0) (U t)‖ := le_abs_self _
      _ ≤ ‖p.toFun t - p.toFun 0‖ * ‖U t‖ := (p.toFun t-p.toFun 0).le_opNorm _
      _ ≤ (Real.sqrt t * ‖p.deriv‖) * ‖U t‖ := by
        gcongr
        simpa only [sub_zero, abs_of_nonneg ht.1] using p.toFun_sub_le ⟨le_rfl,hT.le⟩ ht
      _ = _ := by ring
  have hJest : J₀ v v - Jt v v ≤ (B * ‖i‖ ^ 2) * t * ‖U t‖ ^ 2 := by
    have hnorm : ‖J₀-Jt‖ ≤ B * t := by
      rw [norm_sub_rev]
      simpa only [projIcc_of_mem hT.le ht, Jt, J₀] using hJB ⟨t,ht⟩
    calc
      _ ≤ ‖(J₀-Jt) v v‖ := le_abs_self _
      _ ≤ ‖(J₀-Jt) v‖ * ‖v‖ := ((J₀-Jt) v).le_opNorm _
      _ ≤ (‖J₀-Jt‖ * ‖v‖) * ‖v‖ := by gcongr; exact (J₀-Jt).le_opNorm _
      _ ≤ (B*t * (‖i‖ * ‖U t‖)) * (‖i‖ * ‖U t‖) := by
        have hb : 0 ≤ B * t := mul_nonneg hB ht.1
        gcongr <;> first | positivity | exact hnorm | exact i.le_opNorm _
      _ = _ := by ring
  have het' : E t = Jt v v := het
  rw [hpu, hpz] at hpest
  rw [hsym _ v f₀] at hq
  dsimp only [J₀] at hq hpest hJest
  nlinarith

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
