/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SupportedRadialBallImage
public import Mathlib.Topology.ContinuousOn

/-! # Supported radial shrinking through a common zero radius

Parameters are the literal subset of the original real three-space satisfying
`0 ≤ γ ≤ a < b` and `γ = 0 ↔ a = 0`. At common zero the map is the identity;
otherwise it is the actual supported radial homeomorphism θ(0,a,γ,b).
Both directions have uniform displacement at most `a - γ`, which proves
joint continuity through common zero without any lower bound on `γ / a`.

Reference: Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics
(2) 80 (1964), p.191, the auxiliary shrink in the proof of the useful lemma;
`work/ks-references/Kister1964Microbundles.pdf`,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
The explicit common-zero extension supplies the degenerate case separately.
No engulfing or global microbundle theorem is asserted.
-/

public section
noncomputable section

open Set Topology Metric Filter

namespace Smoothability.DegenerateRadialShrink

/-- The original admissible radius triples, with the literal subspace topology. -/
abbrev Parameters := {r : ℝ × ℝ × ℝ |
  0 ≤ r.2.1 ∧ r.2.1 ≤ r.1 ∧ r.1 < r.2.2 ∧ (r.2.1 = 0 ↔ r.1 = 0)}

@[expose] def sourceRadius (r : Parameters) : ℝ := r.val.1
@[expose] def targetRadius (r : Parameters) : ℝ := r.val.2.1
@[expose] def outerRadius (r : Parameters) : ℝ := r.val.2.2

theorem target_nonneg (r : Parameters) : 0 ≤ targetRadius r := r.property.1
theorem target_le_source (r : Parameters) : targetRadius r ≤ sourceRadius r :=
  r.property.2.1
theorem source_lt_outer (r : Parameters) : sourceRadius r < outerRadius r :=
  r.property.2.2.1
theorem target_eq_zero_iff (r : Parameters) : targetRadius r = 0 ↔ sourceRadius r = 0 :=
  r.property.2.2.2
theorem source_nonneg (r : Parameters) : 0 ≤ sourceRadius r :=
  (target_nonneg r).trans (target_le_source r)
theorem target_lt_outer (r : Parameters) : targetRadius r < outerRadius r :=
  (target_le_source r).trans_lt (source_lt_outer r)

theorem source_pos_of_ne (r : Parameters) (ha : sourceRadius r ≠ 0) :
    0 < sourceRadius r := lt_of_le_of_ne (source_nonneg r) ha.symm

theorem target_pos_of_source_pos (r : Parameters) (ha : 0 < sourceRadius r) :
    0 < targetRadius r := by
  have hγ : targetRadius r ≠ 0 := fun h => ha.ne' ((target_eq_zero_iff r).mp h)
  exact lt_of_le_of_ne (target_nonneg r) hγ.symm

theorem continuous_sourceRadius : Continuous sourceRadius :=
  continuous_fst.comp continuous_subtype_val
theorem continuous_targetRadius : Continuous targetRadius :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
theorem continuous_outerRadius : Continuous outerRadius :=
  continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

/-- The scalar shrink loses between zero and a-γ in radius. The estimate
does not use a ratio bound or even require positivity of the target radius. -/
theorem radius_displacement (a γ b s : ℝ) (ha : 0 < a) (hab : a < b)
    (hγa : γ ≤ a) (hs : 0 ≤ s) :
    0 ≤ s - SupportedRadial.radius 0 a γ b s ∧
      s - SupportedRadial.radius 0 a γ b s ≤ a - γ := by
  have hdiff : 0 ≤ a - γ := sub_nonneg.mpr hγa
  rcases le_total s a with hsa | has
  · rw [SupportedRadial.radius_of_mem_left 0 a γ b s ha hab hs hsa]
    simp only [zero_add, sub_zero]
    have heq : s - s / a * γ = (a - γ) * (s / a) := by
      field_simp [ha.ne']
    rw [heq]
    have hq0 : 0 ≤ s / a := div_nonneg hs ha.le
    have hq1 : s / a ≤ 1 := (div_le_one ha).mpr hsa
    exact ⟨mul_nonneg hdiff hq0, mul_le_of_le_one_right hdiff hq1⟩
  rcases le_total s b with hsb | hbs
  · rw [SupportedRadial.radius_of_mem_right 0 a γ b s ha hab has hsb]
    have heq : s - (γ + (s - a) / (b - a) * (b - γ)) =
        (a - γ) * ((b - s) / (b - a)) := by
      field_simp [sub_ne_zero.mpr hab.ne']
      ring
    rw [heq]
    have hq0 : 0 ≤ (b - s) / (b - a) :=
      div_nonneg (sub_nonneg.mpr hsb) (sub_pos.mpr hab).le
    have hq1 : (b - s) / (b - a) ≤ 1 :=
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_left has b)
    exact ⟨mul_nonneg hdiff hq0, mul_le_of_le_one_right hdiff hq1⟩
  · rw [SupportedRadial.radius_of_ge 0 a γ b s ha hab hbs, sub_self]
    exact ⟨le_rfl, hdiff⟩

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform displacement of the original radial formula on the whole model. -/
theorem dist_map_le (a γ b : ℝ) (ha : 0 < a) (hab : a < b) (hγa : γ ≤ a)
    (x : E) : dist (SupportedRadial.map 0 a γ b x) x ≤ a - γ := by
  by_cases hx : x = 0
  · simpa [hx] using sub_nonneg.mpr hγa
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb := radius_displacement a γ b ‖x‖ ha hab hγa hs.le
  calc
    dist (SupportedRadial.map 0 a γ b x) x =
        ‖((SupportedRadial.radius 0 a γ b ‖x‖ - ‖x‖) / ‖x‖) • x‖ := by
      rw [dist_eq_norm, SupportedRadial.map_eq_smul 0 a γ b x hx,
        sub_div, div_self hs.ne', sub_smul, one_smul]
    _ = |SupportedRadial.radius 0 a γ b ‖x‖ - ‖x‖| := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs,
        div_mul_cancel₀ _ hs.ne']
    _ = ‖x‖ - SupportedRadial.radius 0 a γ b ‖x‖ := by
      rw [abs_sub_comm, abs_of_nonneg hb.1]
    _ ≤ a - γ := hb.2

/-- The actual supported shrink, with the identity at common zero. -/
@[expose] def homeomorph (r : Parameters) : E ≃ₜ E := by
  classical
  exact if ha : sourceRadius r = 0 then Homeomorph.refl E else
    SupportedRadial.homeomorph 0 (sourceRadius r) (targetRadius r) (outerRadius r)
      le_rfl (source_pos_of_ne r ha) (source_lt_outer r)
      (target_pos_of_source_pos r (source_pos_of_ne r ha)) (target_lt_outer r)

/-- Both branches retain the same original forward radial formula. -/
theorem homeomorph_apply_eq_map (r : Parameters) (x : E) :
    homeomorph r x =
      SupportedRadial.map 0 (sourceRadius r) (targetRadius r) (outerRadius r) x := by
  classical
  by_cases ha : sourceRadius r = 0
  · have hγ := (target_eq_zero_iff r).mpr ha
    simp [homeomorph, ha, hγ]
  · simp only [homeomorph, dite_eq_right ha]
    rfl

/-- The actual inverse is the original radial formula with swapped radii,
including the common-zero identity branch. -/
theorem homeomorph_symm_apply_eq_map (r : Parameters) (x : E) :
    (homeomorph r).symm x =
      SupportedRadial.map 0 (targetRadius r) (sourceRadius r) (outerRadius r) x := by
  classical
  by_cases ha : sourceRadius r = 0
  · have hγ := (target_eq_zero_iff r).mpr ha
    simp [homeomorph, ha, hγ]
  · simp only [homeomorph, dite_eq_right ha]
    rfl

@[simp] theorem homeomorph_zero (r : Parameters) : homeomorph r (0 : E) = 0 := by
  rw [homeomorph_apply_eq_map, SupportedRadial.map_zero]

/-- Equal original source and target radii give the actual identity homeomorphism. -/
theorem homeomorph_eq_refl_of_equal_radii (r : Parameters)
    (h : targetRadius r = sourceRadius r) : homeomorph (E := E) r = Homeomorph.refl E := by
  apply Homeomorph.ext
  intro x
  rw [homeomorph_apply_eq_map, h, SupportedRadial.map_self]
  rfl

/-- Every point outside the original outer open ball is fixed. -/
theorem homeomorph_of_le_norm (r : Parameters) (x : E) (hx : outerRadius r ≤ ‖x‖) :
    homeomorph r x = x := by
  classical
  by_cases ha : sourceRadius r = 0
  · simp [homeomorph, ha]
  rw [homeomorph_apply_eq_map]
  exact SupportedRadial.map_of_le_norm 0 (sourceRadius r) (targetRadius r)
    (outerRadius r) (source_pos_of_ne r ha) (source_lt_outer r) x hx

/-- The original source closed ball maps onto the original target closed
ball. At common zero both are the singleton origin and the map is identity. -/
theorem homeomorph_image_closedBall (r : Parameters) :
    homeomorph (E := E) r '' closedBall (0 : E) (sourceRadius r) =
      closedBall (0 : E) (targetRadius r) := by
  classical
  by_cases ha : sourceRadius r = 0
  · have hγ := (target_eq_zero_iff r).mpr ha
    simp [homeomorph, ha, hγ]
  · simpa only [homeomorph, dite_eq_right ha] using
      SupportedRadial.homeomorph_image_closedBall 0 (sourceRadius r)
        (targetRadius r) (outerRadius r) le_rfl (source_pos_of_ne r ha)
        (source_lt_outer r) (target_pos_of_source_pos r (source_pos_of_ne r ha))
        (target_lt_outer r)

/-- The forward displacement is uniformly at most the loss in radius. -/
theorem dist_homeomorph_le (r : Parameters) (x : E) :
    dist (homeomorph r x) x ≤ sourceRadius r - targetRadius r := by
  classical
  by_cases ha : sourceRadius r = 0
  · have hγ := (target_eq_zero_iff r).mpr ha
    simp [homeomorph, ha, hγ]
  rw [homeomorph_apply_eq_map]
  exact dist_map_le (sourceRadius r) (targetRadius r) (outerRadius r)
    (source_pos_of_ne r ha) (source_lt_outer r) (target_le_source r) x

/-- The same uniform bound holds for the inverse. It follows from the
forward bound at the actual inverse point, without any reciprocal ratio bound. -/
theorem dist_homeomorph_symm_le (r : Parameters) (x : E) :
    dist ((homeomorph r).symm x) x ≤ sourceRadius r - targetRadius r := by
  have h := dist_homeomorph_le r ((homeomorph r).symm x)
  rw [(homeomorph r).apply_symm_apply] at h
  exact (dist_comm _ _).trans_le h

/-- Any actual map with this uniform displacement bound is continuous at
a common-zero parameter. The bound itself forces its value there to be x. -/
private theorem continuousAt_commonZero_of_displacement {X : Type*} [MetricSpace X]
    (F : Parameters × X → X)
    (hbound : ∀ z, dist (F z) z.2 ≤ sourceRadius z.1 - targetRadius z.1)
    (z₀ : Parameters × X) (ha : sourceRadius z₀.1 = 0) : ContinuousAt F z₀ := by
  have hγ := (target_eq_zero_iff z₀.1).mpr ha
  have hpoint : F z₀ = z₀.2 := dist_le_zero.mp (by
    simpa only [ha, hγ, sub_self] using hbound z₀)
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have heps : 0 < ε / 2 := half_pos hε
  have hc : Continuous fun z : Parameters × X => sourceRadius z.1 - targetRadius z.1 :=
    (continuous_sourceRadius.comp continuous_fst).sub
      (continuous_targetRadius.comp continuous_fst)
  have hbudget : Tendsto (fun z : Parameters × X =>
      sourceRadius z.1 - targetRadius z.1) (𝓝 z₀) (𝓝 0) := by
    simpa only [ha, hγ, sub_self] using hc.tendsto z₀
  have hr : ∀ᶠ z : Parameters × X in 𝓝 z₀,
      sourceRadius z.1 - targetRadius z.1 < ε / 2 :=
    hbudget.eventually (isOpen_Iio.mem_nhds heps)
  have hx : ∀ᶠ z : Parameters × X in 𝓝 z₀, dist z.2 z₀.2 < ε / 2 :=
    continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds z₀.2 heps)
  rw [hpoint]
  filter_upwards [hr, hx] with z hz hxz
  calc
    dist (F z) z₀.2 ≤ dist (F z) z.2 + dist z.2 z₀.2 := dist_triangle _ _ _
    _ ≤ (sourceRadius z.1 - targetRadius z.1) + dist z.2 z₀.2 :=
      add_le_add (hbound z) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hz hxz
    _ = ε := add_halves ε

/-- Away from common zero, joint forward continuity is the existing
nondegenerate radial-parameter theorem on the original open subtype. -/
theorem continuousOn_homeomorph_positive :
    ContinuousOn (fun z : Parameters × E => homeomorph z.1 z.2)
      {z | 0 < sourceRadius z.1} := by
  let V : Set (Parameters × E) := {z | 0 < sourceRadius z.1}
  have hp : Continuous fun z : V => z.val.1 := continuous_fst.comp continuous_subtype_val
  have hx : Continuous fun z : V => z.val.2 := continuous_snd.comp continuous_subtype_val
  have hc : Continuous fun z : V => SupportedRadial.map 0 (sourceRadius z.val.1)
      (targetRadius z.val.1) (outerRadius z.val.1) z.val.2 :=
    SupportedRadial.continuous_map_of_parameters continuous_const
      (continuous_sourceRadius.comp hp) (continuous_targetRadius.comp hp)
      (continuous_outerRadius.comp hp) hx (fun _ => le_rfl)
      (fun z => z.property) (fun z => source_lt_outer z.val.1)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hc.congr fun z => (homeomorph_apply_eq_map z.val.1 z.val.2).symm

/-- Away from common zero, the same parameter theorem applies with swapped
source and target radii, so actual inverse continuity is also established. -/
theorem continuousOn_homeomorph_symm_positive :
    ContinuousOn (fun z : Parameters × E => (homeomorph z.1).symm z.2)
      {z | 0 < sourceRadius z.1} := by
  let V : Set (Parameters × E) := {z | 0 < sourceRadius z.1}
  have hp : Continuous fun z : V => z.val.1 := continuous_fst.comp continuous_subtype_val
  have hx : Continuous fun z : V => z.val.2 := continuous_snd.comp continuous_subtype_val
  have hc : Continuous fun z : V => SupportedRadial.map 0 (targetRadius z.val.1)
      (sourceRadius z.val.1) (outerRadius z.val.1) z.val.2 :=
    SupportedRadial.continuous_map_of_parameters continuous_const
      (continuous_targetRadius.comp hp) (continuous_sourceRadius.comp hp)
      (continuous_outerRadius.comp hp) hx (fun _ => le_rfl)
      (fun z => target_pos_of_source_pos z.val.1 z.property)
      (fun z => target_lt_outer z.val.1)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hc.congr fun z => (homeomorph_symm_apply_eq_map z.val.1 z.val.2).symm

/-- Genuine joint forward evaluation on the entire admissible parameter
domain, including common zero with arbitrarily small target/source ratio. -/
theorem continuous_homeomorph :
    Continuous fun z : Parameters × E => homeomorph z.1 z.2 := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases ha : sourceRadius z.1 = 0
  · exact continuousAt_commonZero_of_displacement _
      (fun w => dist_homeomorph_le w.1 w.2) z ha
  · exact continuousOn_homeomorph_positive.continuousAt
      ((isOpen_Ioi.preimage (continuous_sourceRadius.comp continuous_fst)).mem_nhds
        (source_pos_of_ne z.1 ha))

/-- Genuine joint inverse evaluation through common zero, proved with the
same uniform displacement bound and without any inverse-continuity grant. -/
theorem continuous_homeomorph_symm :
    Continuous fun z : Parameters × E => (homeomorph z.1).symm z.2 := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases ha : sourceRadius z.1 = 0
  · exact continuousAt_commonZero_of_displacement _
      (fun w => dist_homeomorph_symm_le w.1 w.2) z ha
  · exact continuousOn_homeomorph_symm_positive.continuousAt
      ((isOpen_Ioi.preimage (continuous_sourceRadius.comp continuous_fst)).mem_nhds
        (source_pos_of_ne z.1 ha))

end Model

end Smoothability.DegenerateRadialShrink
