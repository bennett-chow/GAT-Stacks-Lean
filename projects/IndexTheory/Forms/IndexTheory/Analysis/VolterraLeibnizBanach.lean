import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A Leibniz rule for Banach-valued Volterra integrals with a weakly singular derivative

The Banach-valued version of `IndexTheory.VolterraLeibniz` (same statements, values in a complete
normed space `E`).

For `Φ(t) = ∫₀ᵗ φ(t − s, s) ds`, where `τ ↦ φ(τ, s)` is differentiable for `τ > 0` with derivative
`ψ(τ, s)` bounded by `B τ^(−β)` (`β < 1`) and tends to `φ₀(s)` as `τ → 0⁺`, we have
`Φ'(t) = φ₀(t) + ∫₀ᵗ ψ(t − s, s) ds`.
-/

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

namespace IndexTheory

namespace VolterraLeibnizBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {φ ψ : ℝ → ℝ → E} {φ₀ : ℝ → E} {B β T : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Integrability of a weakly singular slice. -/
theorem intervalIntegrable_slice (hβ : β < 1)
    (hψb : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ψ τ s‖ ≤ B * τ ^ (-β))
    (hψc : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T))
    {s : ℝ} (hs : s ∈ Icc 0 T) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    IntervalIntegrable (fun r => ψ r s) volume 0 τ := by
  have hb : IntervalIntegrable (fun r : ℝ => B * r ^ (-β)) volume 0 τ :=
    (intervalIntegrable_rpow' (by linarith)).const_mul B
  refine hb.mono_fun' ?_ ?_
  · rw [uIoc_of_le hτ.1.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact hψc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun r hr => ⟨⟨hr.1, hr.2.trans_lt hτ.2⟩, hs⟩)
  · rw [uIoc_of_le hτ.1.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
    exact hψb s hs r ⟨hr.1, hr.2.trans_lt hτ.2⟩

/-- `φ(τ, s) = φ₀(s) + ∫₀^τ ψ(r, s) dr`. -/
theorem eq_add_integral (hβ : β < 1)
    (hd : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => φ τ s) (ψ τ s) τ)
    (h0 : ∀ s ∈ Icc 0 T, Tendsto (fun τ => φ τ s) (𝓝[>] 0) (𝓝 (φ₀ s)))
    (hψb : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ψ τ s‖ ≤ B * τ ^ (-β))
    (hψc : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T))
    {s : ℝ} (hs : s ∈ Icc 0 T) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    φ τ s = φ₀ s + ∫ r in (0 : ℝ)..τ, ψ r s := by
  have hint := intervalIntegrable_slice hβ hψb hψc hs hτ
  have hIoc : IntegrableOn (fun r => ψ r s) (Ioc 0 τ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1.le).mp hint
  have hIcc : IntegrableOn (fun r => ψ r s) (uIcc 0 τ) volume := by
    rw [uIcc_of_le hτ.1.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hIoc
  have hprim : ContinuousOn (fun a => ∫ r in a..τ, ψ r s) (uIcc 0 τ) :=
    continuousOn_primitive_interval_left (f := fun r => ψ r s) (μ := volume) hIcc
  have hmem : uIcc 0 τ ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hτ.1) (fun r hr => by
      rw [uIcc_of_le hτ.1.le]; exact ⟨hr.1.le, hr.2.le⟩)
  have hlim1 : Tendsto (fun a => ∫ r in a..τ, ψ r s) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..τ, ψ r s)) :=
    ((hprim 0 left_mem_uIcc).tendsto).mono_left (nhdsWithin_le_of_mem hmem)
  have hlim2 : Tendsto (fun a => φ τ s - φ a s) (𝓝[>] 0) (𝓝 (φ τ s - φ₀ s)) :=
    tendsto_const_nhds.sub (h0 s hs)
  have heq : (fun a => ∫ r in a..τ, ψ r s) =ᶠ[𝓝[>] 0] fun a => φ τ s - φ a s := by
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with a ha
    refine integral_eq_sub_of_hasDerivAt (f := fun τ => φ τ s) (fun x hx => ?_) ?_
    · rw [uIcc_of_le ha.2.le] at hx
      exact hd s hs x ⟨ha.1.trans_le hx.1, hx.2.trans_lt hτ.2⟩
    · exact hint.mono_set (by
        rw [uIcc_of_le ha.2.le, uIcc_of_le hτ.1.le]
        exact Icc_subset_Icc ha.1.le le_rfl)
  have h := tendsto_nhds_unique (hlim1.congr' heq) hlim2
  rw [h]
  abel

/-- The singular part `Ψ(u) = ∫₀ᵘ ψ(u − s, s) ds`. -/
def Ψ (ψ : ℝ → ℝ → E) (u : ℝ) : E := ∫ s in (0 : ℝ)..u, ψ (u - s) s

omit [CompleteSpace E] in
theorem Ψ_eq (ψ : ℝ → ℝ → E) (u : ℝ) : Ψ ψ u = ∫ r in (0 : ℝ)..u, ψ r (u - r) := by
  have h := intervalIntegral.integral_comp_sub_left (fun s => ψ (u - s) s) (a := 0) (b := u) u
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [Ψ]
  exact h.symm

theorem ae_ne_restrict (μs : Set ℝ) (t : ℝ) : ∀ᵐ r ∂(volume.restrict μs), r ≠ t :=
  ae_restrict_of_ae (by rw [ae_iff]; simp)

omit [CompleteSpace E] in
/-- Continuity of the singular part on `(0, T)`. -/
theorem continuousAt_Ψ (hβ : β < 1) (hB : 0 ≤ B)
    (hψb : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ψ τ s‖ ≤ B * τ ^ (-β))
    (hψc : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : ContinuousAt (Ψ ψ) t := by
  have hT : (0 : ℝ) ≤ T := ht.1.le.trans ht.2.le
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  let F : ℝ → ℝ → E := fun u r => (Ioc 0 u).indicator (fun r => ψ r (u - r)) r
  have hrep : ∀ u ∈ Ioo 0 T, Ψ ψ u = ∫ r, F u r ∂μ := by
    intro u hu
    rw [Ψ_eq, integral_of_le hu.1.le]
    change _ = ∫ r in Ioc 0 T, (Ioc 0 u).indicator (fun r => ψ r (u - r)) r
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc_right hu.2.le)]
  have hc : ContinuousAt (fun u => ∫ r, F u r ∂μ) t := by
    refine continuousAt_of_dominated (bound := fun r => B * r ^ (-β)) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr ?_
      rw [Measure.restrict_restrict measurableSet_Ioc]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.inter measurableSet_Ioc)
      exact hψc.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
        (fun r hr => by
          refine ⟨⟨hr.1.1, hr.1.2.trans_lt hu.2⟩, ?_⟩
          show u - r ∈ Icc 0 T
          constructor <;> linarith [hr.1.1, hr.1.2, hu.2])
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
      by_cases hru : r ∈ Ioc 0 u
      · simp only [F, indicator_of_mem hru]
        exact hψb (u - r) ⟨by linarith [hru.2], by linarith [hru.1, hu.2]⟩ r
          ⟨hr.1, hru.2.trans_lt hu.2⟩
      · simp only [F, indicator_of_notMem hru, norm_zero]
        exact mul_nonneg hB (Real.rpow_nonneg hr.1.le _)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
        ((intervalIntegrable_rpow' (by linarith)).const_mul B)
    · filter_upwards [ae_ne_restrict (Ioc (0 : ℝ) T) t, ae_restrict_mem measurableSet_Ioc]
        with r hrt hr
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · have hpt : (r, t - r) ∈ Ioo 0 T ×ˢ Ioo 0 T :=
          ⟨⟨hr.1, hlt.trans ht.2⟩, ⟨by linarith, by linarith [hr.1, ht.2]⟩⟩
        have hψat : ContinuousAt (fun p : ℝ × ℝ => ψ p.1 p.2) (r, t - r) :=
          hψc.continuousAt (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpt)
            (prod_mono le_rfl Ioo_subset_Icc_self))
        have hcomp : ContinuousAt (fun u => ψ r (u - r)) t :=
          hψat.comp (f := fun u : ℝ => ((r, u - r) : ℝ × ℝ))
            (continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const))
        refine hcomp.congr ?_
        filter_upwards [Ioi_mem_nhds hlt] with u hu
        simp only [F, indicator_of_mem (show r ∈ Ioc 0 u from ⟨hr.1, (mem_Ioi.mp hu).le⟩)]
      · refine continuousAt_const.congr (f := fun _ => (0 : E)) ?_
        filter_upwards [Iio_mem_nhds hgt] with u hu
        simp only [F, indicator_of_notMem (show r ∉ Ioc 0 u from fun h => absurd h.2 (not_le.mpr hu))]
  refine hc.congr ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (hrep u hu).symm

theorem Ioc_inter_Ioi {s t : ℝ} (hs : 0 ≤ s) : Ioc 0 t ∩ Ioi s = Ioc s t := by
  ext u
  simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩

theorem Ioc_inter_Iio {u t : ℝ} (hu : u ≤ t) : Ioc 0 t ∩ Iio u = Ioo 0 u := by
  ext s
  simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h2⟩

/-- The region `s < u`. -/
def triS : Set (ℝ × ℝ) := {p | p.1 < p.2}

theorem measurableSet_triS : MeasurableSet triS := measurableSet_lt measurable_fst measurable_snd

/-- The convolution integrand `(s, u) ↦ ψ(u − s, s)` on `s < u`. -/
def triH (ψ : ℝ → ℝ → E) : ℝ × ℝ → E := triS.indicator (fun p => ψ (p.2 - p.1) p.1)

/-- Its majorant `B (u − s)^(−β)` on `s < u`. -/
def triG (B β : ℝ) : ℝ × ℝ → ℝ := triS.indicator (fun p => B * (p.2 - p.1) ^ (-β))

theorem triG_nonneg (hB : 0 ≤ B) (p : ℝ × ℝ) : 0 ≤ triG B β p := by
  by_cases hp : p ∈ triS
  · rw [triG, indicator_of_mem hp]
    exact mul_nonneg hB (Real.rpow_nonneg (sub_pos.mpr hp).le _)
  · rw [triG, indicator_of_notMem hp]

theorem triG_slice (B β s : ℝ) :
    (fun u => triG B β (s, u)) = (Ioi s).indicator (fun u => B * (u - s) ^ (-β)) := by
  ext u
  by_cases h : s < u
  · rw [triG, indicator_of_mem (show (s, u) ∈ triS from h), indicator_of_mem (show u ∈ Ioi s from h)]
  · rw [triG, indicator_of_notMem (show (s, u) ∉ triS from h),
      indicator_of_notMem (show u ∉ Ioi s from h)]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem triH_slice_left (ψ : ℝ → ℝ → E) (s : ℝ) :
    (fun u => triH ψ (s, u)) = (Ioi s).indicator (fun u => ψ (u - s) s) := by
  ext u
  by_cases h : s < u
  · rw [triH, indicator_of_mem (show (s, u) ∈ triS from h), indicator_of_mem (show u ∈ Ioi s from h)]
  · rw [triH, indicator_of_notMem (show (s, u) ∉ triS from h),
      indicator_of_notMem (show u ∉ Ioi s from h)]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem triH_slice_right (ψ : ℝ → ℝ → E) (u : ℝ) :
    (fun s => triH ψ (s, u)) = (Iio u).indicator (fun s => ψ (u - s) s) := by
  ext s
  by_cases h : s < u
  · rw [triH, indicator_of_mem (show (s, u) ∈ triS from h), indicator_of_mem (show s ∈ Iio u from h)]
  · rw [triH, indicator_of_notMem (show (s, u) ∉ triS from h),
      indicator_of_notMem (show s ∉ Iio u from h)]

theorem integral_triG_slice (hβ : β < 1) {s t : ℝ} (hs : s ∈ Icc 0 t) :
    ∫ u in Ioc 0 t, triG B β (s, u) = B * ((t - s) ^ (1 - β) / (1 - β)) := by
  rw [triG_slice, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi hs.1, ← integral_of_le hs.2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => x ^ (-β)), sub_self,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : (-β + 1) ≠ 0)]
  congr 1
  rw [show -β + 1 = 1 - β by ring, sub_zero]

theorem measurable_triG (B β : ℝ) : Measurable (triG B β) := by
  unfold triG
  refine Measurable.indicator ?_ measurableSet_triS
  exact ((measurable_snd.sub measurable_fst).pow_const (-β)).const_mul B

theorem integrableOn_triG_slice (hβ : β < 1) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Integrable (fun u => triG B β (s, u)) (volume.restrict (Ioc (0 : ℝ) t)) := by
  rw [triG_slice]
  refine Integrable.indicator ?_ measurableSet_Ioi
  have h1 : IntervalIntegrable (fun u : ℝ => (u - s) ^ (-β)) volume 0 t := by
    have h := (intervalIntegrable_rpow' (r := -β) (a := 0 - s) (b := t - s) (by linarith)).comp_sub_right s
    simpa only [sub_add_cancel] using h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp (h1.const_mul B)

theorem integral_norm_triG_slice_le (hβ : β < 1) (hB : 0 ≤ B) {s t : ℝ} (hs : s ∈ Ioc 0 t) :
    ‖∫ u in Ioc 0 t, ‖triG B β (s, u)‖‖ ≤ B * (t ^ (1 - β) / (1 - β)) := by
  have hnn : (fun u => ‖triG B β (s, u)‖) = fun u => triG B β (s, u) := by
    ext u; exact Real.norm_of_nonneg (triG_nonneg hB _)
  rw [hnn, Real.norm_of_nonneg (integral_nonneg fun u => triG_nonneg hB _),
    integral_triG_slice hβ ⟨hs.1.le, hs.2⟩]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith)) hB
  exact Real.rpow_le_rpow (by linarith [hs.2]) (by linarith [hs.1]) (by linarith)

theorem integrable_triG (hβ : β < 1) (hB : 0 ≤ B) {t : ℝ} (ht : 0 < t) :
    Integrable (triG B β) ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc 0 t))) := by
  have hgm := measurable_triG B β
  refine (integrable_prod_iff hgm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun s => integrableOn_triG_slice hβ ht s, ?_⟩
  have hmeas : AEStronglyMeasurable (fun s => ∫ u in Ioc 0 t, ‖triG B β (s, u)‖)
      (volume.restrict (Ioc (0 : ℝ) t)) :=
    (hgm.norm.aestronglyMeasurable
      (μ := (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc 0 t)))).integral_prod_right'
  have hbd : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)),
      ‖∫ u in Ioc 0 t, ‖triG B β (s, u)‖‖ ≤ B * (t ^ (1 - β) / (1 - β)) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun s hs => integral_norm_triG_slice_le hβ hB hs)
  exact Integrable.mono' (integrable_const _) hmeas hbd

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrable_triH (hβ : β < 1) (hB : 0 ≤ B)
    (hψb : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ψ τ s‖ ≤ B * τ ^ (-β))
    (hψc : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Integrable (triH ψ) ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc 0 t))) := by
  have hprod : (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc 0 t)) =
      (volume.prod volume).restrict (Ioc 0 t ×ˢ Ioc 0 t) := Measure.prod_restrict _ _
  have hHm : AEStronglyMeasurable (triH ψ)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc 0 t))) := by
    rw [hprod]
    refine (aestronglyMeasurable_indicator_iff measurableSet_triS).mpr ?_
    rw [Measure.restrict_restrict measurableSet_triS]
    refine ContinuousOn.aestronglyMeasurable ?_
      (measurableSet_triS.inter (measurableSet_Ioc.prod measurableSet_Ioc))
    refine hψc.comp ((continuous_snd.sub continuous_fst).continuousOn.prodMk
      continuous_fst.continuousOn) ?_
    intro p hp
    have h1 : p.1 < p.2 := hp.1
    have h2 : p.1 ∈ Ioc 0 t := hp.2.1
    have h3 : p.2 ∈ Ioc 0 t := hp.2.2
    show (p.2 - p.1, p.1) ∈ Ioo 0 T ×ˢ Icc 0 T
    exact ⟨⟨sub_pos.mpr h1, by linarith [h3.2, h2.1, ht.2]⟩, ⟨h2.1.le, by linarith [h2.2, ht.2]⟩⟩
  refine (integrable_triG hβ hB ht.1).mono' hHm ?_
  rw [hprod]
  refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
    (Eventually.of_forall fun p hp => ?_)
  have h2 : p.1 ∈ Ioc 0 t := hp.1
  have h3 : p.2 ∈ Ioc 0 t := hp.2
  by_cases hpS : p ∈ triS
  · rw [triH, triG, indicator_of_mem hpS, indicator_of_mem hpS]
    exact hψb p.1 ⟨h2.1.le, by linarith [h2.2, ht.2]⟩ (p.2 - p.1)
      ⟨sub_pos.mpr hpS, by linarith [h3.2, h2.1, ht.2]⟩
  · rw [triH, indicator_of_notMem hpS, norm_zero]
    exact triG_nonneg hB p

omit [CompleteSpace E] in
/-- **Triangle Fubini.** `∫₀ᵗ ∫₀^{t−s} ψ(r, s) dr ds = ∫₀ᵗ Ψ(u) du`, with both integrands integrable. -/
theorem triangle (hβ : β < 1) (hB : 0 ≤ B)
    (hψb : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ψ τ s‖ ≤ B * τ ^ (-β))
    (hψc : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntervalIntegrable (fun s => ∫ r in (0 : ℝ)..(t - s), ψ r s) volume 0 t ∧
    IntervalIntegrable (Ψ ψ) volume 0 t ∧
    ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..(t - s), ψ r s = ∫ u in (0 : ℝ)..t, Ψ ψ u := by
  have hHi := integrable_triH hβ hB hψb hψc ht
  have hi2 : ∀ s ∈ Ioc (0 : ℝ) t,
      ∫ u in Ioc 0 t, triH ψ (s, u) = ∫ r in (0 : ℝ)..(t - s), ψ r s := by
    intro s hs
    rw [triH_slice_left, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi hs.1.le,
      ← integral_of_le hs.2, intervalIntegral.integral_comp_sub_right (fun r => ψ r s), sub_self]
  have hi3 : ∀ u ∈ Ioc (0 : ℝ) t, ∫ s in Ioc 0 t, triH ψ (s, u) = Ψ ψ u := by
    intro u hu
    rw [triH_slice_right, setIntegral_indicator measurableSet_Iio, Ioc_inter_Iio hu.2,
      ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hu.1.le]
    rfl
  have hL : IntegrableOn (fun s => ∫ r in (0 : ℝ)..(t - s), ψ r s) (Ioc 0 t) :=
    hHi.integral_prod_left.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => hi2 s hs))
  have hR : IntegrableOn (Ψ ψ) (Ioc 0 t) :=
    hHi.integral_prod_right.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => hi3 u hu))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr hL,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr hR, ?_⟩
  rw [integral_of_le ht.1.le, integral_of_le ht.1.le]
  calc ∫ s in Ioc 0 t, ∫ r in (0 : ℝ)..(t - s), ψ r s =
        ∫ s in Ioc 0 t, ∫ u in Ioc 0 t, triH ψ (s, u) :=
        setIntegral_congr_fun measurableSet_Ioc (fun s hs => (hi2 s hs).symm)
    _ = ∫ u in Ioc 0 t, ∫ s in Ioc 0 t, triH ψ (s, u) :=
        integral_integral_swap (f := fun s u => triH ψ (s, u)) hHi
    _ = ∫ u in Ioc 0 t, Ψ ψ u := setIntegral_congr_fun measurableSet_Ioc (fun u hu => hi3 u hu)

/-- `∫₀ᵗ φ(t − s, s) ds = ∫₀ᵗ φ₀ + ∫₀ᵗ Ψ`. -/
theorem integral_eq_integral_add (hβ : β < 1) (hB : 0 ≤ B)
    (hd : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => φ τ s) (ψ τ s) τ)
    (h0 : ∀ s ∈ Icc 0 T, Tendsto (fun τ => φ τ s) (𝓝[>] 0) (𝓝 (φ₀ s)))
    (hψb : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ψ τ s‖ ≤ B * τ ^ (-β))
    (hψc : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T))
    (hφ₀c : ContinuousOn φ₀ (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∫ s in (0 : ℝ)..t, φ (t - s) s = (∫ s in (0 : ℝ)..t, φ₀ s) + ∫ u in (0 : ℝ)..t, Ψ ψ u := by
  obtain ⟨hL, -, htri⟩ := triangle hβ hB hψb hψc ht
  have hφ₀i : IntervalIntegrable φ₀ volume 0 t :=
    (hφ₀c.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
  rw [← htri, ← intervalIntegral.integral_add hφ₀i hL]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t by rw [ae_iff]; simp] with s hst hs
  rw [uIoc_of_le ht.1.le] at hs
  exact eq_add_integral hβ hd h0 hψb hψc ⟨hs.1.le, hs.2.trans ht.2.le⟩
    ⟨sub_pos.mpr (lt_of_le_of_ne hs.2 hst), by linarith [hs.1, ht.2]⟩

/-- **Leibniz rule for a Volterra integral with weakly singular derivative.** If `τ ↦ φ(τ, s)` is
differentiable on `(0, T)` with derivative `ψ(τ, s)`, `|ψ(τ, s)| ≤ B τ^(−β)` with `β < 1`,
`φ(τ, s) → φ₀(s)` as `τ → 0⁺`, `ψ` is continuous on `(0, T) × [0, T]` and `φ₀` on `[0, T]`, then
for `0 < t < T`, `d/dt ∫₀ᵗ φ(t − s, s) ds = φ₀(t) + ∫₀ᵗ ψ(t − s, s) ds`. -/
theorem hasDerivAt_integral (hβ : β < 1) (hB : 0 ≤ B)
    (hd : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => φ τ s) (ψ τ s) τ)
    (h0 : ∀ s ∈ Icc 0 T, Tendsto (fun τ => φ τ s) (𝓝[>] 0) (𝓝 (φ₀ s)))
    (hψb : ∀ s ∈ Icc 0 T, ∀ τ ∈ Ioo 0 T, ‖ψ τ s‖ ≤ B * τ ^ (-β))
    (hψc : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Ioo 0 T ×ˢ Icc 0 T))
    (hφ₀c : ContinuousOn φ₀ (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, φ (t - s) s)
      (φ₀ t + ∫ s in (0 : ℝ)..t, ψ (t - s) s) t := by
  have hΨc : ContinuousOn (Ψ ψ) (Ioo 0 T) := fun u hu =>
    (continuousAt_Ψ hβ hB hψb hψc hu).continuousWithinAt
  have hφ₀o : ContinuousOn φ₀ (Ioo 0 T) := hφ₀c.mono Ioo_subset_Icc_self
  have hφ₀i : IntervalIntegrable φ₀ volume 0 t :=
    (hφ₀c.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
  have h1 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, φ₀ s) (φ₀ t) t :=
    integral_hasDerivAt_right hφ₀i (hφ₀o.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hφ₀o.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have h2 : HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, Ψ ψ v) (Ψ ψ t) t :=
    integral_hasDerivAt_right (triangle hβ hB hψb hψc ht).2.1
      (hΨc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (continuousAt_Ψ hβ hB hψb hψc ht)
  refine (h1.add h2).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact integral_eq_integral_add hβ hB hd h0 hψb hψc hφ₀c hu

end VolterraLeibnizBanach

end IndexTheory
