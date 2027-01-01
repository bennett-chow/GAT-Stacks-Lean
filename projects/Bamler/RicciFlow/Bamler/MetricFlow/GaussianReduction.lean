/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Basic
import RicciFlow.Bamler.MetricFlow.GaussianQuantile
import RicciFlow.MeasureTheory.Function.LipschitzApproximation

/-!
# Reduction of the Gaussian regularization law

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 3.3
(arXiv 2008.09298v2, `Lem_met_flow_T_positive`).

In Definition 3.1(6) one may assume `T > 0` and data of the form `u = Φ ∘ f`, with values in
`(0, 1)`. In that case the constant alternative can be dropped. `GaussianRegularizationLaw` is
the full law, exactly the `gaussian_regularization` field of `MetricFlow`. `RestrictedGaussianLaw`
is the restricted one. For Markov kernels the two are equivalent:
`gaussianRegularizationLaw_iff_restricted`.

The zero-parameter case is the source's limit argument. Data with values in `[0, 1]` are
approximated in `L¹` by profiles of Lipschitz functions. For each pair of points the restricted
law then bounds the profile preimages uniformly, and a limit either preserves this bound or
forces a common extreme value `0` or `1`. In the latter case the heat evolution is constant.
`MetricFlow.ofRestrictedGaussianLaw` builds a metric flow from the restricted law.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler

variable {I : Set ℝ} {Slice : I → Type u} [∀ t, MetricSpace (Slice t)]
  [∀ t, MeasurableSpace (Slice t)]

/-- The full Gaussian regularization law of journal Definition 3.1(6): the type of the
`gaussian_regularization` field of `MetricFlow`. -/
def GaussianRegularizationLaw (kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s)) : Prop :=
  ∀ (s t : I) (hst : s < t) (T : NNReal) (u : Slice s → ℝ), Measurable u →
    (∀ y, u y ∈ Icc (0 : ℝ) 1) →
    (0 < T → ∃ f : Slice s → ℝ, LipschitzWith (NNReal.sqrt T)⁻¹ f ∧
      ∀ y, u y = gaussianProfile (f y)) →
    (∃ c : ℝ, ∀ x, (∫ y, u y ∂kernel s t hst.le x) = c) ∨
    ∃ f : Slice t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ f ∧
      ∀ x, (∫ y, u y ∂kernel s t hst.le x) = gaussianProfile (f x)

/-- The restricted law of journal Lemma 3.3: positive parameter, data `Φ ∘ f`, and no constant
alternative. -/
def RestrictedGaussianLaw (kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s)) : Prop :=
  ∀ (s t : I) (hst : s < t) (T : NNReal), 0 < T → ∀ f : Slice s → ℝ,
    LipschitzWith (NNReal.sqrt T)⁻¹ f →
    ∃ g : Slice t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ g ∧
      ∀ x, (∫ y, gaussianProfile (f y) ∂kernel s t hst.le x) = gaussianProfile (g x)

private theorem integral_pos_of_forall_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Integrable g μ) (hpos : ∀ y, 0 < g y) :
    0 < ∫ y, g y ∂μ := by
  refine (integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hg).2 ?_
  have : Function.support g = univ := eq_univ_of_forall fun y => (hpos y).ne'
  simp [this]

/-- The integral of a profile against a probability measure lies strictly between `0` and `1`. -/
theorem integral_gaussianProfile_mem_Ioo {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    (∫ y, gaussianProfile (f y) ∂μ) ∈ Ioo (0 : ℝ) 1 := by
  have hm : Measurable fun y => gaussianProfile (f y) :=
    continuous_gaussianProfile.measurable.comp hf
  have hint : Integrable (fun y => gaussianProfile (f y)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;>
        linarith [(gaussianProfile_mem_Ioo (f y)).1, (gaussianProfile_mem_Ioo (f y)).2])
  refine ⟨integral_pos_of_forall_pos hint fun y => (gaussianProfile_mem_Ioo _).1, ?_⟩
  have h1 := integral_pos_of_forall_pos (μ := μ) (g := fun y => 1 - gaussianProfile (f y))
    ((integrable_const 1).sub hint) fun y => by linarith [(gaussianProfile_mem_Ioo (f y)).2]
  rw [integral_sub (integrable_const 1) hint, integral_const] at h1
  simp at h1
  linarith

/-- The full law implies the restricted law for Markov kernels. -/
theorem GaussianRegularizationLaw.restricted
    {kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s)}
    [hk : ∀ s t hst, IsMarkovKernel (kernel s t hst)] [∀ t, OpensMeasurableSpace (Slice t)]
    (h : GaussianRegularizationLaw kernel) : RestrictedGaussianLaw kernel := by
  intro s t hst T hT f hf
  rcases h s t hst T (fun y => gaussianProfile (f y))
      (continuous_gaussianProfile.comp hf.continuous).measurable
      (fun y => ⟨(gaussianProfile_mem_Ioo _).1.le, (gaussianProfile_mem_Ioo _).2.le⟩)
      (fun _ => ⟨f, hf, fun _ => rfl⟩) with ⟨c, hc⟩ | ⟨g, hg, hgeq⟩
  · rcases isEmpty_or_nonempty (Slice t) with hX | ⟨⟨x₀⟩⟩
    · exact ⟨fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    have hcI : c ∈ Ioo (0 : ℝ) 1 :=
      hc x₀ ▸ integral_gaussianProfile_mem_Ioo _ hf.continuous.measurable
    refine ⟨fun _ => gaussianQuantile ⟨c, hcI⟩, (LipschitzWith.const _).weaken (zero_le),
      fun x => ?_⟩
    rw [hc x, gaussianProfile_gaussianQuantile]
  · exact ⟨g, hg, hgeq⟩

/-- Extreme values propagate across preimage sequences with bounded gaps. -/
private theorem tendsto_gaussianProfile_of_extreme {A B : ℕ → ℝ} {D : ℝ}
    (hAB : ∀ k, |A k - B k| ≤ D) {p : ℝ} (hp : p = 0 ∨ p = 1)
    (hA : Tendsto (fun k => gaussianProfile (A k)) atTop (𝓝 p)) :
    Tendsto (fun k => gaussianProfile (B k)) atTop (𝓝 p) := by
  rcases hp with rfl | rfl
  · have hAbot : Tendsto A atTop atBot := tendsto_atBot.2 fun M =>
      (hA.eventually (gt_mem_nhds (gaussianProfile_mem_Ioo M).1)).mono fun k hk =>
        (strictMono_gaussianProfile.lt_iff_lt.mp hk).le
    have hBbot : Tendsto B atTop atBot :=
      tendsto_atBot_mono (fun k => by linarith [(abs_le.mp (hAB k)).1])
        (tendsto_atBot_add_const_right _ D hAbot)
    exact tendsto_gaussianProfile_atBot.comp hBbot
  · have hAtop : Tendsto A atTop atTop := tendsto_atTop.2 fun M =>
      (hA.eventually (lt_mem_nhds (gaussianProfile_mem_Ioo M).2)).mono fun k hk =>
        (strictMono_gaussianProfile.lt_iff_lt.mp hk).le
    have hBtop : Tendsto B atTop atTop :=
      tendsto_atTop_mono (fun k => by linarith [(abs_le.mp (hAB k)).2])
        (tendsto_atTop_add_const_right _ (-D) hAtop)
    exact tendsto_gaussianProfile_atTop.comp hBtop

/-- One-sided limit bound for interior limits of preimage sequences with bounded gaps. -/
private theorem quantile_sub_le_of_tendsto {A B : ℕ → ℝ} {D : ℝ} (hAB : ∀ k, |A k - B k| ≤ D)
    {p q : Ioo (0 : ℝ) 1} (hA : Tendsto (fun k => gaussianProfile (A k)) atTop (𝓝 p))
    (hB : Tendsto (fun k => gaussianProfile (B k)) atTop (𝓝 q)) :
    gaussianQuantile q - gaussianQuantile p ≤ D := by
  by_contra hgap
  replace hgap := not_le.mp hgap
  set a := gaussianQuantile p
  set b := gaussianQuantile q
  set δ := (b - a - D) / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have h1 : (p : ℝ) < gaussianProfile (a + δ) := by
    rw [← gaussianProfile_gaussianQuantile p]
    exact strictMono_gaussianProfile (by linarith)
  have h2 : gaussianProfile (b - δ) < q := by
    rw [← gaussianProfile_gaussianQuantile q]
    exact strictMono_gaussianProfile (by linarith)
  obtain ⟨k, hk1, hk2⟩ := ((hA.eventually (gt_mem_nhds h1)).and
    (hB.eventually (lt_mem_nhds h2))).exists
  have hAk : A k < a + δ := strictMono_gaussianProfile.lt_iff_lt.mp hk1
  have hBk : b - δ < B k := strictMono_gaussianProfile.lt_iff_lt.mp hk2
  linarith [(abs_le.mp (hAB k)).1]

/-- Two-sided limit bound for interior limits of preimage sequences with bounded gaps. -/
private theorem abs_quantile_sub_le_of_tendsto {A B : ℕ → ℝ} {D : ℝ}
    (hAB : ∀ k, |A k - B k| ≤ D) {p q : Ioo (0 : ℝ) 1}
    (hA : Tendsto (fun k => gaussianProfile (A k)) atTop (𝓝 p))
    (hB : Tendsto (fun k => gaussianProfile (B k)) atTop (𝓝 q)) :
    |gaussianQuantile p - gaussianQuantile q| ≤ D := by
  rw [abs_le]
  constructor
  · linarith [quantile_sub_le_of_tendsto hAB hA hB]
  · linarith [quantile_sub_le_of_tendsto (fun k => (abs_sub_comm (B k) (A k)).trans_le (hAB k))
      hB hA]

/-- A measurable function with values in `[0, 1]` is integrable against a probability measure. -/
private theorem integrable_of_unitInterval {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {u : X → ℝ} (hu : Measurable u) (hu01 : ∀ y, u y ∈ Icc (0 : ℝ) 1) :
    Integrable u μ :=
  Integrable.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hu01 y).1, (hu01 y).2])

/-- One step of the zero-parameter limit: at two given points the heat evolution of data in
`[0, 1]` is within `2/(k+1)` of the profile of a `(t - s)^{-1/2}`-Lipschitz function. -/
private theorem exists_restricted_approx [∀ t, BorelSpace (Slice t)]
    {kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s)}
    [∀ s t hst, IsMarkovKernel (kernel s t hst)] (h : RestrictedGaussianLaw kernel)
    {s t : I} (hst : s < t) {u : Slice s → ℝ} (hu : Measurable u)
    (hu01 : ∀ y, u y ∈ Icc (0 : ℝ) 1) (x₁ x₂ : Slice t) (k : ℕ) :
    ∃ g : Slice t → ℝ, LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)))⁻¹ g ∧
      ∀ x, (x = x₁ ∨ x = x₂) →
        |(∫ y, u y ∂kernel s t hst.le x) - gaussianProfile (g x)| ≤ 2 / (k + 1) := by
  set κ := kernel s t hst.le
  set ν : Measure (Slice s) := κ x₁ + κ x₂
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (k + 1)) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K, w, hw, hw01, hwν⟩ := exists_lipschitzWith_unitInterval_lintegral_lt ν hu hu01 hε
  set a : ℝ := 1 / (k + 3) with ha
  have ha0 : 0 < a := by positivity
  have ha3 : a ≤ 1 / 3 := by
    rw [ha]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  let w' : Slice s → ℝ := fun y => max a (min (w y) (1 - a))
  have hw'L : LipschitzWith K w' := (hw.min_const (1 - a)).const_max a
  have hw'01 (y : Slice s) : w' y ∈ Icc a (1 - a) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hww' (y : Slice s) : |w y - w' y| ≤ a := by
    have h0 := (hw01 y).1
    have h1 := (hw01 y).2
    simp only [w', abs_le]
    constructor
    · rcases le_total (w y) (1 - a) with h2 | h2
      · rw [min_eq_left h2]; rcases le_total a (w y) with h3 | h3
        · rw [max_eq_right h3]; linarith
        · rw [max_eq_left h3]; linarith
      · rw [min_eq_right h2, max_eq_right (by linarith)]; linarith
    · rcases le_total (w y) (1 - a) with h2 | h2
      · rw [min_eq_left h2]; rcases le_total a (w y) with h3 | h3
        · rw [max_eq_right h3]; linarith
        · rw [max_eq_left h3]; linarith
      · rw [min_eq_right h2, max_eq_right (by linarith)]; linarith
  obtain ⟨K', f, hf, hfw⟩ := exists_lipschitzWith_gaussianProfile_comp hw'L ha0
    (by linarith : 1 - a < 1) hw'01
  set T : ℝ≥0 := ((K' + 1) ^ 2)⁻¹ with hTdef
  have hT : 0 < T := inv_pos.mpr (pow_pos (add_pos_of_nonneg_of_pos K'.zero_le_coe one_pos) 2)
  have hfT : LipschitzWith (NNReal.sqrt T)⁻¹ f := by
    have hsq : (NNReal.sqrt T)⁻¹ = K' + 1 := by
      rw [hTdef, NNReal.sqrt_inv, NNReal.sqrt_sq, inv_inv]
    rw [hsq]
    exact hf.weaken le_self_add
  obtain ⟨g, hg, hgeq⟩ := h s t hst T hT f hfT
  refine ⟨g, hg.weaken ?_, fun x hx => ?_⟩
  · have hpos : 0 < NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) :=
      NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr (sub_pos.mpr hst))
    exact inv_anti₀ hpos (NNReal.sqrt_le_sqrt.mpr le_self_add)
  have hκν : κ x ≤ ν := by
    rcases hx with rfl | rfl
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left le_rfl
  have hw'm : Measurable w' := hw'L.continuous.measurable
  have hwm : Measurable w := hw.continuous.measurable
  have hint_u := integrable_of_unitInterval (κ x) hu hu01
  have hint_w' := integrable_of_unitInterval (κ x) hw'm
    (fun y => ⟨ha0.le.trans (hw'01 y).1, (hw'01 y).2.trans (by linarith)⟩)
  have hint_w := integrable_of_unitInterval (κ x) hwm hw01
  rw [← hgeq x]
  simp only [hfw]
  rw [← integral_sub hint_u hint_w']
  -- the `L¹` error against `κ x` is controlled by the error against `ν`
  have hL1 : ∫ y, |u y - w y| ∂κ x ≤ 1 / (k + 1) := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun y => |u y - w y|)
      (ae_of_all _ fun y => abs_nonneg _)
      (by exact (continuous_abs.measurable.comp (hu.sub hwm)).aestronglyMeasurable)]
    have hle : ∫⁻ y, ENNReal.ofReal |u y - w y| ∂κ x < ENNReal.ofReal (1 / (k + 1)) :=
      (lintegral_mono' hκν le_rfl).trans_lt hwν
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc |∫ y, u y - w' y ∂κ x| ≤ ∫ y, |u y - w' y| ∂κ x := abs_integral_le_integral_abs
    _ ≤ ∫ y, (|u y - w y| + a) ∂κ x := by
        refine integral_mono (hint_u.sub hint_w').abs
          ((hint_u.sub hint_w).abs.add (integrable_const a)) fun y => ?_
        calc |u y - w' y| ≤ |u y - w y| + |w y - w' y| := abs_sub_le _ _ _
          _ ≤ |u y - w y| + a := by linarith [hww' y]
    _ = ∫ y, |u y - w y| ∂κ x + a := by
        rw [integral_add (f := fun y => |u y - w y|) (g := fun _ => a)
          (by exact (hint_u.sub hint_w).abs) (integrable_const a), integral_const]
        simp
    _ ≤ 1 / (k + 1) + 1 / (k + 1) := by
        have : a ≤ 1 / (k + 1) := by
          rw [ha]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
    _ = 2 / (k + 1) := by ring

/-- The zero-parameter case of the Gaussian law follows from the restricted law: the source's
limit argument for journal Lemma 3.3. -/
theorem RestrictedGaussianLaw.zero_parameter [∀ t, BorelSpace (Slice t)]
    {kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s)}
    [∀ s t hst, IsMarkovKernel (kernel s t hst)] (h : RestrictedGaussianLaw kernel)
    {s t : I} (hst : s < t) {u : Slice s → ℝ} (hu : Measurable u)
    (hu01 : ∀ y, u y ∈ Icc (0 : ℝ) 1) :
    (∃ c : ℝ, ∀ x, (∫ y, u y ∂kernel s t hst.le x) = c) ∨
    ∃ g : Slice t → ℝ, LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)))⁻¹ g ∧
      ∀ x, (∫ y, u y ∂kernel s t hst.le x) = gaussianProfile (g x) := by
  set U : Slice t → ℝ := fun x => ∫ y, u y ∂kernel s t hst.le x
  set D : ℝ≥0 := (NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)))⁻¹
  have hU01 (x : Slice t) : U x ∈ Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun y => (hu01 y).1, by
      have := integral_mono (integrable_of_unitInterval (kernel s t hst.le x) hu hu01)
        (integrable_const (1 : ℝ)) fun y => (hu01 y).2
      simpa using this⟩
  -- for each pair of points, preimage sequences with bounded gaps and the right limits
  have hpair (x₁ x₂ : Slice t) : ∃ A B : ℕ → ℝ, (∀ k, |A k - B k| ≤ D * dist x₁ x₂) ∧
      Tendsto (fun k => gaussianProfile (A k)) atTop (𝓝 (U x₁)) ∧
      Tendsto (fun k => gaussianProfile (B k)) atTop (𝓝 (U x₂)) := by
    choose g hg hgU using fun k : ℕ => exists_restricted_approx h hst hu hu01 x₁ x₂ k
    have hlim (x : Slice t) (hx : x = x₁ ∨ x = x₂) :
        Tendsto (fun k => gaussianProfile (g k x)) atTop (𝓝 (U x)) := by
      have h2 : Tendsto (fun k : ℕ => (2 : ℝ) / (k + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
        rw [mul_zero] at this
        exact this.congr fun k => by ring
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun k => ?_) h2)
      rw [Real.dist_eq, abs_sub_comm]
      exact hgU k x hx
    refine ⟨fun k => g k x₁, fun k => g k x₂, fun k => ?_, hlim x₁ (Or.inl rfl),
      hlim x₂ (Or.inr rfl)⟩
    have := (hg k).dist_le_mul x₁ x₂
    rwa [Real.dist_eq] at this
  by_cases hext : ∃ x₀, U x₀ ∉ Ioo (0 : ℝ) 1
  · obtain ⟨x₀, hx₀⟩ := hext
    have h01 : U x₀ = 0 ∨ U x₀ = 1 := by
      have := hU01 x₀
      by_contra hne
      push Not at hne
      exact hx₀ ⟨lt_of_le_of_ne this.1 (Ne.symm hne.1), lt_of_le_of_ne this.2 hne.2⟩
    refine Or.inl ⟨U x₀, fun x => ?_⟩
    obtain ⟨A, B, hAB, hA, hB⟩ := hpair x₀ x
    exact tendsto_nhds_unique hB (tendsto_gaussianProfile_of_extreme hAB h01 hA)
  · push Not at hext
    refine Or.inr ⟨fun x => gaussianQuantile ⟨U x, hext x⟩,
      LipschitzWith.of_dist_le_mul fun x y => ?_,
      fun x => (gaussianProfile_gaussianQuantile ⟨U x, hext x⟩).symm⟩
    obtain ⟨A, B, hAB, hA, hB⟩ := hpair x y
    rw [Real.dist_eq]
    exact abs_quantile_sub_le_of_tendsto (p := ⟨U x, hext x⟩) (q := ⟨U y, hext y⟩) hAB hA hB

/-- The restricted law implies the full law for Markov kernels on Borel slices: the
substantive direction of journal Lemma 3.3. -/
theorem RestrictedGaussianLaw.full [∀ t, BorelSpace (Slice t)]
    {kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s)}
    [∀ s t hst, IsMarkovKernel (kernel s t hst)] (h : RestrictedGaussianLaw kernel) :
    GaussianRegularizationLaw kernel := by
  intro s t hst T u hu hu01 hinit
  rcases eq_or_ne T 0 with rfl | hT
  · simpa only [add_zero] using h.zero_parameter hst hu hu01
  · obtain ⟨f, hf, hfu⟩ := hinit (pos_iff_ne_zero.mpr hT)
    obtain ⟨g, hg, hgeq⟩ := h s t hst T (pos_iff_ne_zero.mpr hT) f hf
    obtain rfl : u = fun y => gaussianProfile (f y) := funext hfu
    exact Or.inr ⟨g, hg, hgeq⟩

/-- Journal Lemma 3.3: for Markov kernels on Borel slices, the full Gaussian regularization law
is equivalent to the restricted positive-parameter law without the constant alternative. -/
theorem gaussianRegularizationLaw_iff_restricted [∀ t, BorelSpace (Slice t)]
    {kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s)}
    [∀ s t hst, IsMarkovKernel (kernel s t hst)] :
    GaussianRegularizationLaw kernel ↔ RestrictedGaussianLaw kernel :=
  ⟨GaussianRegularizationLaw.restricted, RestrictedGaussianLaw.full⟩

/-- Every metric flow satisfies the full law, exactly its regularization field. -/
theorem MetricFlow.gaussianRegularizationLaw (F : MetricFlow.{u} I) :
    GaussianRegularizationLaw F.kernel :=
  F.gaussian_regularization

/-- Every metric flow satisfies the restricted law of journal Lemma 3.3. -/
theorem MetricFlow.restrictedGaussianLaw (F : MetricFlow.{u} I) :
    RestrictedGaussianLaw F.kernel :=
  F.gaussianRegularizationLaw.restricted

/-- Build a metric flow from complete separable Borel slices and Markov kernels with the
identity and reproduction laws, assuming only the restricted Gaussian law of Lemma 3.3. -/
def MetricFlow.ofRestrictedGaussianLaw (Slice : I → Type u)
    [metric : ∀ t, MetricSpace (Slice t)] [complete : ∀ t, CompleteSpace (Slice t)]
    [separable : ∀ t, TopologicalSpace.SeparableSpace (Slice t)]
    [measurableSpace : ∀ t, MeasurableSpace (Slice t)] [borelSpace : ∀ t, BorelSpace (Slice t)]
    (kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s))
    [markov : ∀ s t hst, IsMarkovKernel (kernel s t hst)]
    (kernel_refl : ∀ t, kernel t t le_rfl = Kernel.id)
    (kernel_comp : ∀ (r s t : I) (hrs : r ≤ s) (hst : s ≤ t),
      (kernel r s hrs) ∘ₖ (kernel s t hst) = kernel r t (hrs.trans hst))
    (h : RestrictedGaussianLaw kernel) : MetricFlow.{u} I where
  Slice := Slice
  metric := metric
  complete := complete
  separable := separable
  measurableSpace := measurableSpace
  borelSpace := borelSpace
  kernel := kernel
  markov := markov
  kernel_refl := kernel_refl
  kernel_comp := kernel_comp
  gaussian_regularization := h.full

end Bamler

end
