/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Coherence
import HarmonicMaps.Analysis.Convex.ClippedHausdorff
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measurability of the original coherence error

The normalized clipped-plane supremum is jointly lower semicontinuous in its
base point and positive admissible radius, even for an arbitrarily assigned family. A fixed tuple
witnessing a strict lower bound persists nearby. The actual family supplies
inner points for its clipped-plane continuity; no regularity of the assignment
is imposed. Its known finite bound then gives an ordinary square-error Dini
integral on positive intervals. Source: Chow--Jiang--Naber, Chapter 6,
`eq: delta_L x,r;K def` and `eq: 6pt22 05042025`, working book v36
and later.
-/
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- Joint lower semicontinuity of the original error. Equality at the base
cutoff is permitted; all query scales in the supremum remain strict. -/
theorem lowerSemicontinuousOn_coherenceError_joint
    (hδ : (δ : ℝ) ≤ 1 / 4) {A : ℝ} (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) :
    LowerSemicontinuousOn
      (fun p : (ball (0 : E) 1) × ℝ =>
        Reifenberg.coherenceError (ball 0 1) c L p.1 p.2 A)
      {p | 0 < p.2 ∧ c p.1 ≤ p.2} := by
  intro p hp η hη
  have hr0 : 0 < p.2 := hp.1
  have hA0 : 0 < A := by linarith
  simp only [Reifenberg.coherenceError, lt_iSup_iff] at hη
  obtain ⟨y₁, hy₁, y₂, hy₂, s₁, s₂, hl₁, hh₁, hl₂, hh₂, hη⟩ := hη
  obtain ⟨q₁, hq₁, hd₁⟩ := hF.query_plane_intersects_inner_ball p.1.property hr0 hp.2
    hA0 hAmax hy₁ hl₁ hh₁
  obtain ⟨q₂, hq₂, hd₂⟩ := hF.query_plane_intersects_inner_ball p.1.property hr0 hp.2
    hA0 hAmax hy₂ hl₂ hh₂
  have hd₁' : dist q₁ p.1 < (3 / 2 + (δ : ℝ)) * p.2 := hd₁
  have hd₂' : dist q₂ p.1 < (3 / 2 + (δ : ℝ)) * p.2 := hd₂
  have hinner : 2 * max (dist q₁ p.1) (dist q₂ p.1) < A * p.2 := by
    have hδr := mul_le_mul_of_nonneg_right hδ hr0.le
    have hAr := mul_le_mul_of_nonneg_right hA hr0.le
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact max_lt (by nlinarith) (by nlinarith)
  have hclip := ((L y₁ s₁).convex.starConvex hq₁).continuousOn_hausdorffEDist_inter_moving_ball
    ((L y₂ s₂).convex.starConvex hq₂)
  have hopen : IsOpen {q : E × ℝ | 2 * max (dist q₁ q.1) (dist q₂ q.1) < q.2} := by
    apply isOpen_lt
    · fun_prop
    · fun_prop
  have hinner_mem : ((p.1 : E), A * p.2) ∈
      {q : E × ℝ | 2 * max (dist q₁ q.1) (dist q₂ q.1) < q.2} := hinner
  have hclipAt := hclip.continuousAt (hopen.mem_nhds hinner_mem)
  have hbase : Continuous (fun q : (ball (0 : E) 1) × ℝ => ((q.1 : E), A * q.2)) := by
    fun_prop
  have hfixed : ContinuousAt (fun q : (ball (0 : E) 1) × ℝ =>
      hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball q.1 (A * q.2))
        ((L y₂ s₂ : Set E) ∩ ball q.1 (A * q.2)) / ENNReal.ofReal q.2) p :=
    ENNReal.Tendsto.div (hclipAt.comp_of_eq hbase.continuousAt rfl)
      (Or.inr (ENNReal.ofReal_pos.mpr hr0).ne')
      (ENNReal.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt)
      (Or.inl ENNReal.ofReal_ne_top)
  have hval := hfixed.eventually (lt_mem_nhds hη)
  have hc₁ : ∀ᶠ q : (ball (0 : E) 1) × ℝ in 𝓝 p, dist y₁ q.1 < A * q.2 := by
    exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hy₁.1
  have hc₂ : ∀ᶠ q : (ball (0 : E) 1) × ℝ in 𝓝 p, dist y₂ q.1 < A * q.2 := by
    exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hy₂.1
  have hscale : ContinuousAt (fun q : (ball (0 : E) 1) × ℝ => A * q.2) p := by fun_prop
  have hu₁ := hscale.eventually (lt_mem_nhds (hh₁.trans_le (min_le_left _ _)))
  have hu₂ := hscale.eventually (lt_mem_nhds (hh₂.trans_le (min_le_left _ _)))
  have hdiv : ContinuousAt (fun q : (ball (0 : E) 1) × ℝ => q.2 / A) p := by fun_prop
  have hlo₁ := hdiv.eventually (gt_mem_nhds ((le_max_right _ _).trans_lt hl₁))
  have hlo₂ := hdiv.eventually (gt_mem_nhds ((le_max_right _ _).trans_lt hl₂))
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [hval, hc₁, hc₂, hu₁, hu₂, hlo₁, hlo₂]
    with q hq hcq₁ hcq₂ huq₁ huq₂ hloq₁ hloq₂
  simp only [Reifenberg.coherenceError, lt_iSup_iff]
  exact ⟨y₁, ⟨hcq₁, hy₁.2⟩, y₂, ⟨hcq₂, hy₂.2⟩, s₁, s₂,
    max_lt ((le_max_left _ _).trans_lt hl₁) hloq₁,
    lt_min huq₁ (hh₁.trans_le (min_le_right _ _)),
    max_lt ((le_max_left _ _).trans_lt hl₂) hloq₂,
    lt_min huq₂ (hh₂.trans_le (min_le_right _ _)), hq⟩

/-- The original raw coherence error is lower semicontinuous on positive
admissible base radii, without regularity assumptions on the assigned planes. -/
theorem lowerSemicontinuousOn_coherenceError
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) :
    LowerSemicontinuousOn (fun r => Reifenberg.coherenceError (ball 0 1) c L x r A)
      (Ici (c x) ∩ Ioi 0) := by
  exact (hF.lowerSemicontinuousOn_coherenceError_joint hδ hA hAmax).comp
    (g := fun r : ℝ => ((⟨x, hx⟩ : ball (0 : E) 1), r))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨hr.2, hr.1⟩)

/-- The original error is measurable for any measure restricted to a closed
positive-radius interval above the base stopping scale. -/
theorem aemeasurable_coherenceError_restrict_Icc
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A d R : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hd : 0 < d) (hcd : c x ≤ d) (μ : Measure ℝ) :
    AEMeasurable (fun r => Reifenberg.coherenceError (ball 0 1) c L x r A)
      (μ.restrict (Icc d R)) := by
  have hlsc := (hF.lowerSemicontinuousOn_coherenceError hδ hx hA hAmax).mono
    (show Icc d R ⊆ Ici (c x) ∩ Ioi 0 from fun r hr =>
      ⟨hcd.trans hr.1, hd.trans_le hr.1⟩)
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
  exact (lowerSemicontinuous_restrict_iff.mpr hlsc).measurable

section Measurability
variable [MeasurableSpace E] [BorelSpace E]

/-- The error squared, extended by zero outside positive admissible radii,
is jointly measurable on the actual base ball and radius line. -/
private theorem measurable_sq_coherenceError_admissible
    (hδ : (δ : ℝ) ≤ 1 / 4) {A : ℝ} (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) :
    Measurable (fun p : (ball (0 : E) 1) × ℝ =>
      if 0 < p.2 ∧ c p.1 ≤ p.2 then
        Reifenberg.coherenceError (ball 0 1) c L p.1 p.2 A ^ 2 else 0) := by
  classical
  let D : Set ((ball (0 : E) 1) × ℝ) := {p | 0 < p.2 ∧ c p.1 ≤ p.2}
  have hcm : Measurable (fun x : ball (0 : E) 1 => c x) :=
    hF.cutoff_lipschitz.continuousOn.domRestrict.measurable
  have hDm : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le (hcm.comp measurable_fst) measurable_snd)
  have hDfun : Measurable (fun p : D =>
      Reifenberg.coherenceError (ball 0 1) c L p.val.1 p.val.2 A ^ 2) :=
    (lowerSemicontinuous_restrict_iff.mpr
      (hF.lowerSemicontinuousOn_coherenceError_joint hδ hA hAmax)).measurable.pow_const 2
  exact hDfun.dite measurable_const hDm

/-- The full actual weighted square-coherence integral is measurable in the
base point, including zero cutoffs and infinite values. The upper endpoint
is arbitrary; a reversed closed interval is empty, never a signed integral. -/
theorem measurable_lintegral_sq_coherenceError
    (hδ : (δ : ℝ) ≤ 1 / 4) {A R : ℝ} (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) :
    Measurable (fun x : ball (0 : E) 1 =>
      ∫⁻ s in Icc (c x) R, Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) := by
  classical
  let F : (ball (0 : E) 1) × ℝ → ℝ≥0∞ := fun p =>
    if 0 < p.2 ∧ c p.1 ≤ p.2 then
      Reifenberg.coherenceError (ball 0 1) c L p.1 p.2 A ^ 2 else 0
  have hFm : Measurable F := hF.measurable_sq_coherenceError_admissible hδ hA hAmax
  have hwm : Measurable (fun s : ℝ => ENNReal.ofReal s⁻¹) := by fun_prop
  let G : (ball (0 : E) 1) × ℝ → ℝ≥0∞ := fun p =>
    if p.2 ≤ R then ENNReal.ofReal p.2⁻¹ * F p else 0
  have hGm : Measurable G := ((hwm.comp measurable_snd).mul hFm).ite
    (measurableSet_le measurable_snd measurable_const) measurable_const
  have hm : Measurable (fun x : ball (0 : E) 1 => ∫⁻ s, G (x, s) ∂volume) :=
    hGm.lintegral_prod_right'
  convert hm using 1
  funext x
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hwm
    _ measurableSet_Icc (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro s
  by_cases hs0 : 0 < s
  · by_cases hcs : c x ≤ s
    · by_cases hsR : s ≤ R
      · simp [G, F, hsR, hs0, hcs, Set.mem_Icc, Pi.mul_apply]
      · simp [G, F, hsR, hcs, Set.mem_Icc]
    · have hn : s ∉ Icc (c x) R := fun h => hcs h.1
      simp [G, F, hcs, hn]
  · have hsle : s ≤ 0 := le_of_not_gt hs0
    have hw0 : ENNReal.ofReal s⁻¹ = 0 :=
      ENNReal.ofReal_eq_zero.mpr (inv_nonpos.mpr hsle)
    by_cases hsI : s ∈ Icc (c x) R
    · simp [G, F, hs0, hw0, hsI, Pi.mul_apply]
    · simp [G, F, hs0, hsI]

end Measurability

end IsReifenbergSubspaceFamily

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- The square-coherence Dini integrand has an ordinary Lebesgue integral
on every closed positive-radius interval above the base stopping scale. -/
theorem integrableOn_sq_coherenceError_div
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A d R : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hd : 0 < d) (hcd : c x ≤ d) :
    IntegrableOn (fun r =>
      (Reifenberg.coherenceError (ball 0 1) c L x r A).toReal ^ 2 / r) (Icc d R) := by
  have hm := hF.aemeasurable_coherenceError_restrict_Icc hδ hx hA hAmax hd hcd (R := R) volume
  apply IntegrableOn.of_bound measure_Icc_lt_top
    ((hm.ennreal_toReal.pow_const 2).div measurable_id.aemeasurable).aestronglyMeasurable
    (16 * (δ : ℝ) ^ 2 / d)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr0 : 0 < r := hd.trans_le hr.1
  have he := hF.coherenceError_le hδ hx hr0 (hcd.trans hr.1) hA hAmax
  have he' : (Reifenberg.coherenceError (ball 0 1) c L x r A).toReal ≤ 4 * (δ : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] using h
  have hsq : (Reifenberg.coherenceError (ball 0 1) c L x r A).toReal ^ 2 ≤
      16 * (δ : ℝ) ^ 2 := by
    nlinarith [ENNReal.toReal_nonneg (a := Reifenberg.coherenceError (ball 0 1) c L x r A)]
  change ‖(Reifenberg.coherenceError (ball 0 1) c L x r A).toReal ^ 2 / r‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hr0.le)]
  exact (div_le_div_of_nonneg_right hsq hr0.le).trans
    (div_le_div_of_nonneg_left (by positivity) hd hr.1)

/-- The weighted extended square-error integral is exactly the ordinary Dini
integral on a closed positive interval above the stopping scale. Finiteness and
measurability follow from the original family; neither is a caller premise. -/
theorem lintegral_sq_coherenceError_eq_ofReal_integral
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A d R : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hd : 0 < d) (hcd : c x ≤ d) :
    (∫⁻ r in Icc d R, Reifenberg.coherenceError (ball 0 1) c L x r A ^ 2
      ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) =
        ENNReal.ofReal (∫ r in Icc d R,
          (Reifenberg.coherenceError (ball 0 1) c L x r A).toReal ^ 2 / r) := by
  have hm := hF.aemeasurable_coherenceError_restrict_Icc hδ hx hA hAmax hd hcd (R := R) volume
  have hi := hF.integrableOn_sq_coherenceError_div hδ hx hA hAmax hd hcd (R := R)
  have hn : 0 ≤ᵐ[volume.restrict (Icc d R)] (fun r =>
      (Reifenberg.coherenceError (ball 0 1) c L x r A).toReal ^ 2 / r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact div_nonneg (sq_nonneg _) (hd.le.trans hr.1)
  have hw : AEMeasurable (fun r : ℝ => ENNReal.ofReal r⁻¹)
      (volume.restrict (Icc d R)) := by fun_prop
  rw [restrict_withDensity measurableSet_Icc,
    lintegral_withDensity_eq_lintegral_mul₀ hw (hm.pow_const 2),
    ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr0 : 0 < r := hd.trans_le hr.1
  have hf : Reifenberg.coherenceError (ball 0 1) c L x r A ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hF.coherenceError_le hδ hx hr0 (hcd.trans hr.1) hA hAmax)
  change ENNReal.ofReal r⁻¹ * Reifenberg.coherenceError (ball 0 1) c L x r A ^ 2 = _
  rw [ENNReal.ofReal_div_of_pos hr0, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf, ENNReal.ofReal_inv_of_pos hr0, div_eq_mul_inv, mul_comm]

end IsReifenbergSubspaceFamily
