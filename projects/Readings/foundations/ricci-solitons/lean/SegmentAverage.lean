/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Recovering mass on an isometric segment from ambient ball densities

An ambient ball may pick up mass off the segment. Reverse the order of integration
to remove this contribution in the limit. The parameter measure is Lebesgue length.
Then identify the measure on any Borel set covered by countably many such segments.

The last specialization uses the constants of the angular defect calculation
on orientable shrinking four-manifolds. The geometry supplying the cover, linear
bound, pointwise densities and identification of the defect is external.
-/

noncomputable section

open Filter Metric Set MeasureTheory Topology

namespace RicciFlow.SegmentAverage

variable {Y : Type*} [MetricSpace Y]
variable {a b : ℝ} {γ : ℝ → Y}

/-- The parameter values whose open balls of radius r contain y. -/
def centers (γ : ℝ → Y) (a b r : ℝ) (y : Y) : Set ℝ :=
  {s | dist y (γ s) < r} ∩ Icc a b

/-- The normalized length of the set of centers. -/
def weight (γ : ℝ → Y) (a b r : ℝ) (y : Y) : ℝ :=
  volume.real (centers γ a b r y) / (2 * r)

/-- A ball meeting the segment can see at most four radii of parameter length.
The coarser bound suffices for dominated convergence. -/
theorem weight_bound (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t)
    {r : ℝ} (hr : 0 < r) (y : Y) : ‖weight γ a b r y‖ ≤ 2 := by
  rw [weight, Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg (by positivity))]
  rw [div_le_iff₀ (by positivity : 0 < 2 * r)]
  by_cases h : (centers γ a b r y).Nonempty
  · obtain ⟨s, hs, hsi⟩ := h
    have hsub : centers γ a b r y ⊆ ball s (2 * r) := by
      rintro t ⟨ht, hti⟩
      change dist y (γ t) < r at ht
      change dist y (γ s) < r at hs
      rw [mem_ball, ← hγ t hti s hsi, two_mul]
      exact lt_of_le_of_lt (dist_triangle_left _ _ _) (add_lt_add ht hs)
    refine (measureReal_mono hsub).trans ?_
    rw [Real.ball_eq_Ioo, Real.volume_real_Ioo]
    exact max_le (by linarith) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [hr.le]

/-- At a point strictly inside the segment, all small balls cut out exactly 2r. -/
theorem weight_interior (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), weight γ a b r (γ s) = 1 := by
  obtain ⟨ha, hb⟩ := hs
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha), Ioo_mem_nhdsGT (sub_pos.mpr hb)]
    with r hr hr'
  have hset : centers γ a b r (γ s) = ball s r := by
    ext t
    change dist (γ s) (γ t) < r ∧ t ∈ Icc a b ↔ t ∈ ball s r
    have eq (ht : t ∈ Icc a b) : dist (γ s) (γ t) = dist t s :=
      (hγ s ⟨ha.le, hb.le⟩ t ht).trans (dist_comm _ _)
    constructor
    · rintro ⟨h, ht⟩
      rwa [mem_ball, ← eq ht]
    · intro ht
      have hi : t ∈ Icc a b := by
        rw [Real.ball_eq_Ioo] at ht
        exact ⟨by linarith [ht.1, hr.2], by linarith [ht.2, hr'.2]⟩
      exact ⟨(eq hi).trans_lt (mem_ball.mp ht), hi⟩
  have hpos : 0 < r := hr.1
  rw [weight, hset, Real.ball_eq_Ioo, Real.volume_real_Ioo,
    show s + r - (s - r) = 2 * r by ring, max_eq_left (by positivity), div_self (by positivity)]

/-- At a point off the compact segment, no sufficiently small ball reaches it. -/
theorem weight_outside (hc : Continuous γ) {y : Y} (hy : y ∉ γ '' Icc a b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), weight γ a b r y = 0 := by
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp
    ((isCompact_Icc.image hc).isClosed.isOpen_compl.mem_nhds hy)
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  have hempty : centers γ a b r y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro s ⟨hs, hsi⟩
    have hsy : γ s ∈ ball y d := by
      rw [mem_ball, dist_comm]
      exact lt_trans hs hr.2
    exact hsub hsy ⟨s, hsi, rfl⟩
  simp [weight, hempty]

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable (μ : Measure Y) [IsFiniteMeasure μ]

/-- Open ball incidence, divided by the diameter of the parameter interval. -/
def kernel (γ : ℝ → Y) (r s : ℝ) : Y → ℝ :=
  (ball (γ s) r).indicator (fun _ => 1 / (2 * r))

theorem integrable_kernel (hc : Continuous γ) (a b r : ℝ) :
    Integrable (Function.uncurry (kernel γ r))
      ((volume.restrict (Icc a b)).prod μ) := by
  have hs : MeasurableSet {p : ℝ × Y | dist p.2 (γ p.1) < r} :=
    (isOpen_lt (continuous_snd.dist (hc.comp continuous_fst)) continuous_const).measurableSet
  exact (integrable_const (1 / (2 * r))).indicator hs

omit [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem integral_ball (γ : ℝ → Y) (r s : ℝ) :
    ∫ y, kernel γ r s y ∂μ = μ.real (ball (γ s) r) / (2 * r) := by
  rw [kernel, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one_div]

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem integral_centers (hc : Continuous γ) (a b r : ℝ) (y : Y) :
    ∫ s in Icc a b, kernel γ r s y = weight γ a b r y := by
  have hs : MeasurableSet {s | dist y (γ s) < r} :=
    (isOpen_lt (continuous_const.dist hc) continuous_const).measurableSet
  change ∫ s in Icc a b, {s | dist y (γ s) < r}.indicator (fun _ => 1 / (2 * r)) s = _
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one_div, measureReal_restrict_apply hs]
  rfl

/-- Fubini changes the ambient mass in each ball to the length of its set of centers. -/
theorem exchange (hc : Continuous γ) (a b r : ℝ) :
    ∫ s in Icc a b, μ.real (ball (γ s) r) / (2 * r) =
      ∫ y, weight γ a b r y ∂μ := by
  have hi := integral_integral_swap (integrable_kernel μ hc a b r)
  simpa only [integral_ball, integral_centers hc] using hi

omit [SecondCountableTopology Y] [IsFiniteMeasure μ] [BorelSpace Y] in
theorem weight_limit [NullSingletonClass μ] (hc : Continuous γ)
    (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t) :
    ∀ᵐ y ∂μ, Tendsto (fun r => weight γ a b r y) (𝓝[>] (0 : ℝ))
      (𝓝 ((γ '' Icc a b).indicator (fun _ => (1 : ℝ)) y)) := by
  have avoid (z : Y) : ∀ᵐ y ∂μ, y ≠ z := by
    simp [ae_iff]
  filter_upwards [avoid (γ a), avoid (γ b)] with y ha hb
  by_cases hy : y ∈ γ '' Icc a b
  · rw [indicator_of_mem hy]
    obtain ⟨s, hs, rfl⟩ := hy
    have hai : a < s := hs.1.lt_of_ne (fun e => ha (congrArg γ e.symm))
    have hbi : s < b := hs.2.lt_of_ne (fun e => hb (congrArg γ e))
    apply tendsto_const_nhds.congr'
    filter_upwards [weight_interior hγ ⟨hai, hbi⟩] with r hr using hr.symm
  · rw [indicator_of_notMem hy]
    apply tendsto_const_nhds.congr'
    filter_upwards [weight_outside hc hy] with r hr using hr.symm

/-- The integral of the one-dimensional ambient ball density counts the
mass on the entire closed segment in the limit, with no off-segment term. -/
theorem integral_density_limit [NullSingletonClass μ] (hc : Continuous γ)
    (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t) :
    Tendsto (fun r => ∫ s in Icc a b, μ.real (ball (γ s) r) / (2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ.real (γ '' Icc a b))) := by
  have ht : Tendsto (fun r => ∫ y, weight γ a b r y ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y, (γ '' Icc a b).indicator (fun _ => (1 : ℝ)) y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
    · apply Eventually.of_forall
      intro r
      simpa only [Function.uncurry_apply_pair, integral_centers hc] using
        (integrable_kernel μ hc a b r).integral_prod_right.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      exact Eventually.of_forall (weight_bound hγ hr.1)
    · exact integrable_const _
    · exact weight_limit μ hc hγ
  simpa only [exchange μ hc, integral_indicator_const _
    (isCompact_Icc.image hc).measurableSet, smul_eq_mul, mul_one] using ht

/-- The integral of a bounded limiting density on a segment gives its mass,
even when every small ambient ball about the segment also charges its complement. -/
theorem segment_mass [NullSingletonClass μ] (hc : Continuous γ)
    (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t)
    {C : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b,
      μ.real (ball (γ s) r) ≤ C * (2 * r))
    {g : ℝ → ℝ} (hd : ∀ s ∈ Ioo a b, Tendsto
      (fun r => μ.real (ball (γ s) r) / (2 * r)) (𝓝[>] (0 : ℝ)) (𝓝 (g s))) :
    μ.real (γ '' Icc a b) = ∫ s in Icc a b, g s := by
  apply tendsto_nhds_unique (integral_density_limit μ hc hγ)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · apply Eventually.of_forall
    intro r
    simpa only [Function.uncurry_apply_pair, integral_ball] using
      (integrable_kernel μ hc a b r).integral_prod_left.aestronglyMeasurable
  · filter_upwards [hb, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r h hr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))]
      with s hs
    have hpos : 0 < 2 * r := mul_pos (by norm_num) hr.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg hpos.le)]
    exact (div_le_iff₀ hpos).mpr (h s hs)
  · exact integrable_const _
  · have heq : Ioo a b =ᵐ[volume] Icc a b := Ioo_ae_eq_Icc
    rw [← Measure.restrict_congr_set heq]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
      with s hs using hd s hs

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
/-- Distance from the starting point, plus the starting parameter, recovers
the parameter anywhere on the segment. -/
theorem parameter_image (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t)
    (A : Set ℝ) :
    (fun y => dist y (γ a) + a) ⁻¹' A ∩ γ '' Icc a b = γ '' (A ∩ Icc a b) := by
  have hp (s : ℝ) (hs : s ∈ Icc a b) : dist (γ s) (γ a) + a = s := by
    rw [hγ s hs a (left_mem_Icc.mpr (hs.1.trans hs.2)), Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hs.1), sub_add_cancel]
  ext y
  constructor
  · rintro ⟨h, s, hs, rfl⟩
    exact ⟨s, ⟨(hp s hs) ▸ (show dist (γ s) (γ a) + a ∈ A from h), hs⟩, rfl⟩
  · rintro ⟨s, ⟨h, hs⟩, rfl⟩
    refine ⟨?_, s, hs, rfl⟩
    change dist (γ s) (γ a) + a ∈ A
    rwa [hp s hs]

omit [SecondCountableTopology Y] [BorelSpace Y] in
/-- Linear growth rules out atoms, including at the endpoints. -/
theorem no_atoms {C : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y,
    μ.real (ball y r) ≤ C * (2 * r)) : NullSingletonClass μ := by
  constructor
  intro y
  apply (measureReal_eq_zero_iff (measure_ne_top μ {y})).mp
  refine le_antisymm ?_ measureReal_nonneg
  have ht : Tendsto (fun r => C * (2 * r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => C * (2 * r)) := by fun_prop
    have ht' : Tendsto (fun r : ℝ => C * (2 * r)) (𝓝[>] (0 : ℝ)) (𝓝 (C * (2 * 0))) :=
      hcont.continuousWithinAt.tendsto
    rwa [mul_zero, mul_zero] at ht'
  apply ge_of_tendsto ht
  filter_upwards [hb, self_mem_nhdsWithin] with r hr h
  exact (measureReal_mono (singleton_subset_iff.mpr (mem_ball_self h))).trans (hr y)

/-- Apply the averaging identity to subintervals and use uniqueness of measures
on the line. The interval need not meet the set of interest in an interval. -/
theorem parameter_measure (hc : Continuous γ)
    (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t)
    {C : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y, μ.real (ball y r) ≤ C * (2 * r))
    {E : Set Y} (hE : MeasurableSet E) {c : ℝ} (hpos : 0 ≤ c)
    (hd : ∀ s ∈ Ioo a b, Tendsto (fun r => μ.real (ball (γ s) r) / (2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 ((γ ⁻¹' E).indicator (fun _ => c) s))) :
    (μ.restrict (γ '' Icc a b)).map (fun y => dist y (γ a) + a) =
      ENNReal.ofReal c • volume.restrict ((γ ⁻¹' E) ∩ Icc a b) := by
  have := no_atoms μ hb
  have hp : Measurable (fun y => dist y (γ a) + a) :=
    ((continuous_id.dist continuous_const).add continuous_const).measurable
  apply Measure.ext_of_Icc
  intro u v _
  rw [Measure.map_apply hp measurableSet_Icc, Measure.restrict_apply (hp measurableSet_Icc),
    parameter_image hγ, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
    smul_eq_mul, inter_left_comm, Icc_inter_Icc]
  have hi : Icc (u ⊔ a) (v ⊓ b) ⊆ Icc a b := Icc_subset_Icc le_sup_right inf_le_right
  have ho : Ioo (u ⊔ a) (v ⊓ b) ⊆ Ioo a b := Ioo_subset_Ioo le_sup_right inf_le_right
  have hm := segment_mass μ hc (a := u ⊔ a) (b := v ⊓ b)
    (fun s hs t ht => hγ s (hi hs) t (hi ht)) (C := C)
    (hb.mono fun _ hr s _ => hr (γ s)) (g := (γ ⁻¹' E).indicator (fun _ => c))
    (fun s hs => hd s (ho hs))
  have he := hc.measurable hE
  rw [integral_indicator_const _ he, smul_eq_mul, mul_comm, measureReal_restrict_apply he,
    measureReal_def, measureReal_def] at hm
  have hf : volume ((γ ⁻¹' E) ∩ Icc (u ⊔ a) (v ⊓ b)) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hm, ENNReal.ofReal_mul hpos,
    ENNReal.ofReal_toReal hf]

omit [SecondCountableTopology Y] in
/-- Isometries transport ordinary parameter length to Hausdorff length. -/
theorem segment_length (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t)
    {A : Set ℝ} (ha : A ⊆ Icc a b) :
    Measure.hausdorffMeasure 1 (γ '' A) = volume A := by
  have hi : Isometry (γ ∘ (Subtype.val : Icc a b → ℝ)) :=
    isometry_iff_dist_eq.mpr fun s t => hγ s s.prop t t.prop
  have hj : Isometry (Subtype.val : Icc a b → ℝ) := isometry_subtype_coe
  have he : A ⊆ range (Subtype.val : Icc a b → ℝ) := by rwa [Subtype.range_coe]
  have h := (hi.hausdorffMeasure_image (Or.inl (zero_le_one' ℝ)) (Subtype.val ⁻¹' A)).trans
    (hj.hausdorffMeasure_image (Or.inl (zero_le_one' ℝ)) _).symm
  rwa [image_comp, image_preimage_eq_of_subset he, hausdorffMeasure_real] at h

/-- The ambient ball densities determine the restriction on every Borel piece. -/
theorem segment_restriction (hc : Continuous γ)
    (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = dist s t)
    {C : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y, μ.real (ball y r) ≤ C * (2 * r))
    {E : Set Y} (hE : MeasurableSet E) {c : ℝ} (hpos : 0 ≤ c)
    (hd : ∀ s ∈ Ioo a b, Tendsto (fun r => μ.real (ball (γ s) r) / (2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 ((γ ⁻¹' E).indicator (fun _ => c) s))) :
    μ.restrict (γ '' Icc a b) =
      ENNReal.ofReal c • (Measure.hausdorffMeasure 1).restrict (E ∩ γ '' Icc a b) := by
  ext A hA
  have hp : Measurable (fun y => dist y (γ a) + a) :=
    ((continuous_id.dist continuous_const).add continuous_const).measurable
  have h := congrArg (fun τ : Measure ℝ => τ (γ ⁻¹' A))
    (parameter_measure μ hc hγ hb hE hpos hd)
  rw [Measure.map_apply hp (hc.measurable hA), Measure.restrict_apply (hp (hc.measurable hA)),
    parameter_image hγ, image_preimage_inter, Measure.smul_apply,
    Measure.restrict_apply (hc.measurable hA), ← inter_assoc, ← preimage_inter] at h
  rw [Measure.restrict_apply hA, Measure.smul_apply, Measure.restrict_apply hA,
    ← inter_assoc, ← image_preimage_inter γ (Icc a b) (A ∩ E),
    segment_length hγ inter_subset_right]
  exact h

/-- Countably many possibly overlapping segments suffice. A singleton may be covered
by a degenerate segment whose interior density condition is vacuous. -/
theorem covered_restriction {ι : Type*} [Countable ι] {ℓ : ι → ℝ} {σ : ι → ℝ → Y}
    (hc : ∀ i, Continuous (σ i))
    (hσ : ∀ i, ∀ s ∈ Icc 0 (ℓ i), ∀ t ∈ Icc 0 (ℓ i), dist (σ i s) (σ i t) = dist s t)
    {C : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y, μ.real (ball y r) ≤ C * (2 * r))
    {E : Set Y} (hE : MeasurableSet E) (hcov : E ⊆ ⋃ i, σ i '' Icc 0 (ℓ i))
    {c : ℝ} (hpos : 0 ≤ c)
    (hd : ∀ i, ∀ s ∈ Ioo 0 (ℓ i), Tendsto (fun r => μ.real (ball (σ i s) r) / (2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 ((σ i ⁻¹' E).indicator (fun _ => c) s))) :
    μ.restrict E = ENNReal.ofReal c • (Measure.hausdorffMeasure 1).restrict E := by
  have hu : μ.restrict (⋃ i, σ i '' Icc 0 (ℓ i)) =
      (ENNReal.ofReal c • (Measure.hausdorffMeasure 1).restrict E).restrict
        (⋃ i, σ i '' Icc 0 (ℓ i)) := by
    apply Measure.restrict_iUnion_congr.mpr
    intro i
    rw [Measure.restrict_smul, Measure.restrict_restrict' hE, inter_comm]
    exact segment_restriction μ (hc i) (hσ i) hb hE hpos (hd i)
  have h := Measure.restrict_congr_mono hcov hu
  rwa [Measure.restrict_smul, Measure.restrict_restrict_of_subset (Subset.refl E)] at h

/-- The numerical coefficient when the interior density is 2π on E and zero
elsewhere, and the defect is eight times the restriction of the ambient measure. -/
theorem angular_defect {ι : Type*} [Countable ι] {ℓ : ι → ℝ} {σ : ι → ℝ → Y}
    (hc : ∀ i, Continuous (σ i))
    (hσ : ∀ i, ∀ s ∈ Icc 0 (ℓ i), ∀ t ∈ Icc 0 (ℓ i), dist (σ i s) (σ i t) = dist s t)
    {C : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y, μ.real (ball y r) ≤ C * (2 * r))
    {E : Set Y} (hE : MeasurableSet E) (hcov : E ⊆ ⋃ i, σ i '' Icc 0 (ℓ i))
    (hd : ∀ i, ∀ s ∈ Ioo 0 (ℓ i), Tendsto (fun r => μ.real (ball (σ i s) r) / (2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 ((σ i ⁻¹' E).indicator (fun _ => 2 * Real.pi) s))) :
    (8 : ENNReal) • μ.restrict E =
      ENNReal.ofReal (16 * Real.pi) • (Measure.hausdorffMeasure 1).restrict E := by
  have hp : 0 ≤ 2 * Real.pi := by positivity
  rw [covered_restriction μ hc hσ hb hE hcov hp hd, smul_smul,
    show 16 * Real.pi = 8 * (2 * Real.pi) by ring, ENNReal.ofReal_mul (by norm_num)]
  norm_num

end RicciFlow.SegmentAverage
