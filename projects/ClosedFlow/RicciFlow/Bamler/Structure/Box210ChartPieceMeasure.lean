/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210TransportGood

/-! # The measure-theoretic layer of `Box210ChartPieceStatement`

Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit` (a) (l.5293–5302).

For measurable embeddings `Φ : X → Y`, `Φ_k : X → Y'` of a measure space `(X, vol)` and a
measurable `Q ⊆ X` with `vol(Q) < ∞`, suppose that `ν(Φ(B)) = ∫_B a dvol` and
`ν_k(Φ_k(B)) = ∫_B a_k dvol` for every measurable `B ⊆ Q`. Then

* `restrict_image_eq_map_withDensity`: `ν|_{Φ(Q)} = Φ_* ((a dvol)|_Q)`;
* `chartPiece_generic`: if on `Q` we have `(1 - ε) a ≤ a_k`, `0 ≤ a ≤ C`, `0 ≤ a_k`,
  `|a_k - a| ≤ η`, `|f ∘ Φ| ≤ M` and `|f_k ∘ Φ_k - f ∘ Φ| ≤ η`, then
  `(1 - ε) ν(Φ(Q)) ≤ ν_k(Φ_k(Q))`, `f_k` is `ν_k`-integrable on `Φ_k(Q)` and
  `|∫_{Φ_k(Q)} f_k dν_k - ∫_{Φ(Q)} f dν| ≤ (η (C + η) + M η) vol(Q)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

section Generic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **A measure given by a density on the images of the subsets of `Q`** is the push-forward of
the weighted measure restricted to `Q`. -/
theorem restrict_image_eq_map_withDensity (vol : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (ν : Measure Y) {Φ : X → Y} (hΦ : MeasurableEmbedding Φ) (a : X → ℝ)
    (hν : ∀ B ⊆ Q, MeasurableSet B → ν (Φ '' B) = ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol) :
    ν.restrict (Φ '' Q) =
      Measure.map Φ ((vol.restrict Q).withDensity fun x => ENNReal.ofReal (a x)) := by
  ext S hS
  rw [Measure.restrict_apply hS, Measure.map_apply hΦ.measurable hS,
    withDensity_apply _ (hΦ.measurable hS), Measure.restrict_restrict (hΦ.measurable hS),
    inter_comm S, ← image_inter_preimage, inter_comm (Φ ⁻¹' S)]
  exact hν _ inter_subset_left (hQ.inter (hΦ.measurable hS))

/-- The set integral over the image, read on `Q` against the density. -/
theorem setIntegral_image_eq_of_density (vol : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (ν : Measure Y) {Φ : X → Y} (hΦ : MeasurableEmbedding Φ) {a : X → ℝ} (ha : Measurable a)
    (ha0 : ∀ x ∈ Q, 0 ≤ a x)
    (hν : ∀ B ⊆ Q, MeasurableSet B → ν (Φ '' B) = ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol)
    (f : Y → ℝ) :
    (∫ y in Φ '' Q, f y ∂ν) = ∫ x in Q, a x * f (Φ x) ∂vol := by
  rw [restrict_image_eq_map_withDensity vol hQ ν hΦ a hν, hΦ.integral_map]
  change ∫ x, f (Φ x) ∂(vol.restrict Q).withDensity (fun x => ((a x).toNNReal : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul ha.real_toNNReal]
  refine setIntegral_congr_fun hQ fun x hx => ?_
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (ha0 x hx), smul_eq_mul]

/-- Integrability on the image, read on `Q` against the density. -/
theorem integrableOn_image_iff_of_density (vol : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (ν : Measure Y) {Φ : X → Y} (hΦ : MeasurableEmbedding Φ) {a : X → ℝ} (ha : Measurable a)
    (ha0 : ∀ x ∈ Q, 0 ≤ a x)
    (hν : ∀ B ⊆ Q, MeasurableSet B → ν (Φ '' B) = ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol)
    (f : Y → ℝ) :
    IntegrableOn f (Φ '' Q) ν ↔ IntegrableOn (fun x => a x * f (Φ x)) Q vol := by
  rw [IntegrableOn, restrict_image_eq_map_withDensity vol hQ ν hΦ a hν, hΦ.integrable_map_iff]
  change Integrable (f ∘ Φ) ((vol.restrict Q).withDensity (fun x => ((a x).toNNReal : ℝ≥0∞))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul ha.real_toNNReal]
  refine integrable_congr ((ae_restrict_iff' hQ).2 (Eventually.of_forall fun x hx => ?_))
  simp only [Function.comp_apply, NNReal.smul_def, Real.coe_toNNReal _ (ha0 x hx), smul_eq_mul]

variable {Y' : Type*} [MeasurableSpace Y']

/-- **The generic chart-piece estimate.** See the module docstring. -/
theorem chartPiece_generic (vol : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (hvQ : vol Q ≠ ∞) (ν : Measure Y) (νk : Measure Y') {Φ : X → Y} {Φk : X → Y'}
    (hΦ : MeasurableEmbedding Φ) (hΦk : MeasurableEmbedding Φk) {a ak : X → ℝ}
    (ha : Measurable a) (hak : Measurable ak)
    (hν : ∀ B ⊆ Q, MeasurableSet B → ν (Φ '' B) = ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol)
    (hνk : ∀ B ⊆ Q, MeasurableSet B → νk (Φk '' B) = ∫⁻ x in B, ENNReal.ofReal (ak x) ∂vol)
    {f : Y → ℝ} {fk : Y' → ℝ} (hf : AEStronglyMeasurable (fun x => f (Φ x)) (vol.restrict Q))
    (hfk : AEStronglyMeasurable (fun x => fk (Φk x)) (vol.restrict Q)) {ε C M η : ℝ}
    (hη : 0 ≤ η) (ha0 : ∀ x ∈ Q, 0 ≤ a x) (hak0 : ∀ x ∈ Q, 0 ≤ ak x)
    (haC : ∀ x ∈ Q, a x ≤ C)
    (hlow : ∀ x ∈ Q, (1 - ε) * a x ≤ ak x) (hakη : ∀ x ∈ Q, |ak x - a x| ≤ η)
    (hfM : ∀ x ∈ Q, |f (Φ x)| ≤ M) (hfη : ∀ x ∈ Q, |fk (Φk x) - f (Φ x)| ≤ η) :
    ENNReal.ofReal (1 - ε) * ν (Φ '' Q) ≤ νk (Φk '' Q) ∧ IntegrableOn fk (Φk '' Q) νk ∧
      |(∫ y in Φk '' Q, fk y ∂νk) - ∫ y in Φ '' Q, f y ∂ν| ≤
        (η * (C + η) + M * η) * vol.real Q := by
  have : IsFiniteMeasure (vol.restrict Q) := isFiniteMeasure_restrict.2 hvQ
  refine ⟨?_, ?_, ?_⟩
  · rw [hν Q subset_rfl hQ, hνk Q subset_rfl hQ]
    by_cases hε : 0 ≤ 1 - ε
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hQ fun x hx => ?_
      rw [← ENNReal.ofReal_mul hε]
      exact ENNReal.ofReal_le_ofReal (hlow x hx)
    · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
      exact bot_le
  · rw [integrableOn_image_iff_of_density vol hQ νk hΦk hak hak0 hνk]
    refine Integrable.of_bound (hak.aestronglyMeasurable.mul hfk) ((C + η) * (M + η))
      ((ae_restrict_iff' hQ).2 (Eventually.of_forall fun x hx => ?_))
    have h1 : |ak x| ≤ C + η := by
      rw [abs_of_nonneg (hak0 x hx)]
      linarith [(abs_le.1 (hakη x hx)).2, haC x hx]
    have h2 : |fk (Φk x)| ≤ M + η := by
      have := abs_sub_abs_le_abs_sub (fk (Φk x)) (f (Φ x))
      linarith [hfη x hx, hfM x hx]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · rw [setIntegral_image_eq_of_density vol hQ νk hΦk hak hak0 hνk,
      setIntegral_image_eq_of_density vol hQ ν hΦ ha ha0 hν]
    have hint : ∀ {g : X → ℝ} {b : X → ℝ} (_ : Measurable b) (B : ℝ),
        AEStronglyMeasurable g (vol.restrict Q) →
        (∀ x ∈ Q, |b x * g x| ≤ B) → IntegrableOn (fun x => b x * g x) Q vol :=
      fun hb B hg hB => Integrable.of_bound (hb.aestronglyMeasurable.mul hg) B
        ((ae_restrict_iff' hQ).2 (Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs]
          exact hB x hx))
    have hpt : ∀ x ∈ Q, |ak x * fk (Φk x) - a x * f (Φ x)| ≤ η * (C + η) + M * η := by
      intro x hx
      have h1 : ak x ≤ C + η := by linarith [(abs_le.1 (hakη x hx)).2, haC x hx]
      rw [show ak x * fk (Φk x) - a x * f (Φ x) =
        ak x * (fk (Φk x) - f (Φ x)) + (ak x - a x) * f (Φ x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hak0 x hx)]
      have e1 : ak x * |fk (Φk x) - f (Φ x)| ≤ (C + η) * η :=
        mul_le_mul h1 (hfη x hx) (abs_nonneg _) ((hak0 x hx).trans h1)
      have e2 : |ak x - a x| * |f (Φ x)| ≤ η * M :=
        mul_le_mul (hakη x hx) (hfM x hx) (abs_nonneg _) hη
      linarith
    have hBk : ∀ x ∈ Q, |ak x * fk (Φk x)| ≤ (C + η) * (M + η) := by
      intro x hx
      have h1 : |ak x| ≤ C + η := by
        rw [abs_of_nonneg (hak0 x hx)]
        linarith [(abs_le.1 (hakη x hx)).2, haC x hx]
      have h2 : |fk (Φk x)| ≤ M + η := by
        have := abs_sub_abs_le_abs_sub (fk (Φk x)) (f (Φ x))
        linarith [hfη x hx, hfM x hx]
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have hB : ∀ x ∈ Q, |a x * f (Φ x)| ≤ C * M := by
      intro x hx
      rw [abs_mul, abs_of_nonneg (ha0 x hx)]
      exact mul_le_mul (haC x hx) (hfM x hx) (abs_nonneg _) ((ha0 x hx).trans (haC x hx))
    rw [← integral_sub (hint hak _ hfk hBk) (hint ha _ hf hB), ← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := vol.restrict Q)
      (f := fun x => ak x * fk (Φk x) - a x * f (Φ x)) (C := η * (C + η) + M * η)
      ((ae_restrict_iff' hQ).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]
        exact hpt x hx))
    rwa [measureReal_restrict_apply_univ] at h

end Generic

end RicciFlow.Bamler.Structure
