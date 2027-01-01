/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.LipschitzMassInitialEnergy

/-!
# Exact moving energy and strong continuity at every clock

Reversing each positive-time prefix makes its far endpoint an initial time.
The proved initial-energy averaging theorem then gives exact energy there,
including the far endpoint of the original closed slab.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private lemma reverse_preserving (s : ℝ) :
    MeasurePreserving (fun t : ℝ => s - t) (timeMeasure s) (timeMeasure s) := by
  have h := (volume.measurePreserving_sub_left s).restrict_image_emb
    (Homeomorph.subLeft s).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) s)
  simpa only [timeMeasure, image_const_sub_Icc, sub_self, sub_zero] using h

private lemma reverse_ae {T s : ℝ} (hsT : s ≤ T) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂timeMeasure T, P t) : ∀ᵐ t ∂timeMeasure s, P (s - t) := by
  have hμ : timeMeasure s ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hsT) le_rfl
  exact (reverse_preserving s).quasiMeasurePreserving.ae (ae_mono hμ hP)

private lemma reverse_memLp {Y : Type*} [NormedAddCommGroup Y]
    {T s : ℝ} (hsT : s ≤ T) (U : timeL2 Y T) :
    MemLp (fun t => U (s - t)) 2 (timeMeasure s) := by
  have hμ : timeMeasure s ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hsT) le_rfl
  exact ((Lp.memLp U).mono_measure hμ).comp_measurePreserving (reverse_preserving s)

private lemma reverse_timeH1 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (p : timeH1 Y T) :
    ∃ q : timeH1 Y s, ∀ t ∈ Icc (0 : ℝ) s, q.toFun t = p.toFun (s - t) := by
  let hf := (reverse_memLp hs.2 p.deriv).neg
  let f : timeL2 Y s := hf.toLp (fun t => -p.deriv (s - t))
  let q := timeH1.mk (p.toFun s) f
  refine ⟨q, ?_⟩
  intro t ht
  have he : (fun r => f r) =ᵐ[timeMeasure s] (fun r => -p.deriv (s - r)) := hf.coeFn_toLp
  have hsub : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) s :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hs.1⟩ ht)
  have hi : (∫ r in (0 : ℝ)..t, f r) = ∫ r in (0 : ℝ)..t, -p.deriv (s - r) :=
    intervalIntegral.integral_congr_ae_restrict (ae_mono (Measure.restrict_mono hsub le_rfl) he)
  change p.toFun s + (∫ r in (0 : ℝ)..t, f r) = _
  rw [hi, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]
  simp only [sub_zero]
  have hst : s - t ∈ Icc (0 : ℝ) T := by
    constructor <;> linarith [ht.1, ht.2, hs.2]
  rw [← p.toFun_sub_toFun hst hs]
  abel


theorem moving_mass_energy_eq_and_continuous
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J)
    (hsym : ∀ t a b, J t a b = J t b a)
    {C B : ℝ} (hC : 0 < C) (hco : ∀ t a, C * ‖a‖ ^ 2 ≤ J t a a)
    (hB : 0 ≤ B)
    (hLip : ∀ s t : Icc (0 : ℝ) T, ‖J t - J s‖ ≤ B * |(t : ℝ) - s|)
    (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i))
    (E : ℝ → ℝ) (hE : ContinuousOn E (Icc 0 T))
    (hEa : E =ᵐ[timeMeasure T]
      (fun t => J (projIcc 0 T hT.le t) (i (U t)) (i (U t))))
    (v : Icc (0 : ℝ) T → L)
    (hvp : ∀ t z, J t (v t) (i z) = p.toFun t z)
    (hvc : ∀ b, Continuous (fun t => J t (v t) b)) :
    (∀ t : Icc (0 : ℝ) T, E t = J t (v t) (v t)) ∧ Continuous v
 := by
  have hpos (t : Icc (0 : ℝ) T) (a : L) : 0 ≤ J t a a :=
    (mul_nonneg hC.le (sq_nonneg _)).trans (hco t a)
  have heq (s : Icc (0 : ℝ) T) : E s = J s (v s) (v s) := by
    by_cases hs0 : (s : ℝ) = 0
    · have hs : s = ⟨0, le_rfl, hT.le⟩ := Subtype.ext hs0
      subst s
      have hp0 : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)).comp i := by
        ext z
        exact (hvp ⟨0, le_rfl, hT.le⟩ z).symm
      have hJB (t : Icc (0 : ℝ) T) : ‖J t - J ⟨0, le_rfl, hT.le⟩‖ ≤ B * (t : ℝ) := by
        simpa only [sub_zero, abs_of_nonneg t.property.1] using hLip ⟨0, le_rfl, hT.le⟩ t
      exact (moving_mass_energy_initial_of_lipschitz hT i hi J hJ hsym hpos hB hJB
        U p hp (v ⟨0, le_rfl, hT.le⟩) hp0 E hE hEa).1
    · have hs : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs0)
      let ρ : Icc (0 : ℝ) s → Icc (0 : ℝ) T := fun r =>
        ⟨s - r, by constructor <;> linarith [r.property.1, r.property.2, s.property.2]⟩
      have hρ : Continuous ρ :=
        (continuous_const.sub continuous_subtype_val).subtype_mk _
      let JR := fun r => J (ρ r)
      have hJR : Continuous JR := hJ.comp hρ
      have hρ0 : ρ ⟨0, le_rfl, hs.le⟩ = s := by ext; exact sub_zero _
      have hJB (r : Icc (0 : ℝ) s) :
          ‖JR r - JR ⟨0, le_rfl, hs.le⟩‖ ≤ B * (r : ℝ) := by
        have hh := hLip s (ρ r)
        have hd : (ρ r : ℝ) - s = -(r : ℝ) := by dsimp only [ρ]; ring
        simpa only [JR, hρ0, hd, abs_neg, abs_of_nonneg r.property.1] using hh
      let hUR := reverse_memLp s.property.2 U
      let UR : timeL2 X s := hUR.toLp (fun t => U (s - t))
      obtain ⟨q, hq⟩ := reverse_timeH1 s.property p
      have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : s - t ∈ Icc (0 : ℝ) T := by
        constructor <;> linarith [ht.1, ht.2, s.property.2]
      have hpR : q.toFun =ᵐ[timeMeasure s]
          (fun t => (JR (projIcc (0 : ℝ) (s : ℝ) hs.le t) (i (UR t))).comp i) := by
        filter_upwards [reverse_ae s.property.2 hp, hUR.coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with t ht hu htK
        rw [hq t htK, ht, hu]
        simp only [JR, ρ, projIcc_of_mem hs.le htK, projIcc_of_mem hT.le (hr t htK)]
      have hpR0 : q.toFun 0 = (JR ⟨0, le_rfl, hs.le⟩ (v s)).comp i := by
        rw [hq 0 ⟨le_rfl, hs.le⟩, sub_zero]
        ext z
        simpa only [JR, hρ0, ContinuousLinearMap.comp_apply] using (hvp s z).symm
      let ER := fun t : ℝ => E (s - t)
      have hER : ContinuousOn ER (Icc (0 : ℝ) s) :=
        hE.comp (continuous_const.sub continuous_id).continuousOn hr
      have hERa : ER =ᵐ[timeMeasure s]
          (fun t => JR (projIcc (0 : ℝ) (s : ℝ) hs.le t) (i (UR t)) (i (UR t))) := by
        filter_upwards [reverse_ae s.property.2 hEa, hUR.coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with t ht hu htK
        dsimp only [ER]
        rw [ht, hu]
        simp only [JR, ρ, projIcc_of_mem hs.le htK, projIcc_of_mem hT.le (hr t htK)]
      have hh := (moving_mass_energy_initial_of_lipschitz hs i hi JR hJR
        (fun r => hsym (ρ r)) (fun r => hpos (ρ r)) hB hJB
        UR q hpR (v s) hpR0 ER hER hERa).1
      simpa only [ER, sub_zero, JR, hρ0] using hh
  refine ⟨heq, ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro s
  have hbd (t : Icc (0 : ℝ) T) : C * ‖v t - v s‖ ^ 2 ≤
      E t - 2 * J t (v t) (v s) + J t (v s) (v s) := by
    have hh := hco t (v t - v s)
    simp only [map_sub, sub_apply] at hh
    rw [hsym t (v s) (v t), ← heq] at hh
    linarith
  have ht : Tendsto (fun t : Icc (0 : ℝ) T =>
      E t - 2 * J t (v t) (v s) + J t (v s) (v s)) (𝓝 s) (𝓝 0) := by
    have hEc := continuousOn_iff_continuous_domRestrict.mp hE
    have hmc : Continuous (fun t => J t (v s) (v s)) := by fun_prop
    have hh := ((hEc.sub ((hvc (v s)).const_mul 2)).add hmc).tendsto s
    change Tendsto (fun t : Icc (0 : ℝ) T =>
      E t - 2 * J t (v t) (v s) + J t (v s) (v s)) (𝓝 s)
      (𝓝 (E s - 2 * J s (v s) (v s) + J s (v s) (v s))) at hh
    have hz : E s - 2 * J s (v s) (v s) + J s (v s) (v s) = 0 := by rw [heq]; ring
    rwa [hz] at hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hC (sq_pos_of_pos hε)))] with t ht'
  rw [dist_eq_norm]
  have hh := (hbd t).trans_lt ht'
  have hh' : ‖v t - v s‖ ^ 2 < ε ^ 2 := by
    by_contra hn
    have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hC.le
    linarith
  nlinarith [norm_nonneg (v t - v s)]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
