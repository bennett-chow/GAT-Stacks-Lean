/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import HarmonicMaps.MeasureTheory.LipschitzFullRankImage
import HarmonicMaps.MeasureTheory.ParameterDensity

/-!
# Actual same-subset samples in derivative-range directions
-/

section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section

private lemma eventually_image_point_approximates_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) {S : Set E} {a : E}
    {A : E →L[ℝ] F} (hA : HasFDerivAt f A a)
    (ha : ∀ v : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (S ∩ closedBall (a + t • v) (ε * t)).Nonempty)
    (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ b ∈ S,
      ‖f b - f a - t • A v‖ ≤ ε * t := by
  let δ : ℝ := (ε / 2) / (C + 1)
  have hC : 0 < (C : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos (half_pos hε) hC
  have hcoef : (C : ℝ) * δ ≤ ε / 2 := by
    calc
      (C : ℝ) * δ ≤ ((C : ℝ) + 1) * δ := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hC.ne'
  have hline : HasDerivAt (fun t : ℝ => f (a + t • v)) (A v) 0 :=
    hA.hasLineDerivAt v
  have herr₀ : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖f (a + t • v) - f a - t • A v‖ ≤ (ε / 2) * ‖t‖ := by
    simpa only [zero_add, zero_smul, add_zero] using
      (hasDerivAt_iff_isLittleO_nhds_zero.mp hline).bound (half_pos hε)
  have herr : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖f (a + t • v) - f a - t • A v‖ ≤ (ε / 2) * ‖t‖ :=
    herr₀.filter_mono nhdsWithin_le_nhds
  filter_upwards [ha v δ hδ, herr, self_mem_nhdsWithin] with t ht herror htpos
  obtain ⟨b, hbS, hb⟩ := ht
  have hblip : ‖f b - f (a + t • v)‖ ≤ (C : ℝ) * (δ * t) := by
    have hh := hf.dist_le_mul b (a + t • v)
    rw [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hb C.coe_nonneg)
  have herror' : ‖f (a + t • v) - f a - t • A v‖ ≤ (ε / 2) * t := by
    simpa only [Real.norm_of_nonneg htpos.le] using herror
  refine ⟨b, hbS, ?_⟩
  calc
    ‖f b - f a - t • A v‖ =
        ‖(f b - f (a + t • v)) + (f (a + t • v) - f a - t • A v)‖ := by
      congr 1
      abel
    _ ≤ ‖f b - f (a + t • v)‖ + ‖f (a + t • v) - f a - t • A v‖ :=
      norm_add_le _ _
    _ ≤ (C : ℝ) * (δ * t) + (ε / 2) * t := add_le_add hblip herror'
    _ ≤ ε * t := by nlinarith [mul_le_mul_of_nonneg_right hcoef htpos.le]

/-- At almost every spatial point of a Lipschitz image, every actual full-rank
preimage in the subset supplies samples from the SAME parameter subset in every derivative
direction at every sufficiently small positive scale. The exceptional set is
chosen before the direction, relative error, or any blow-up sequence. -/
theorem LipschitzWith.ae_all_preimages_with_image_samples
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) (S : Set E) :
    ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      ∀ a ∈ S, f a = y → DifferentiableAt ℝ f a ∧
        Function.Injective (fderiv ℝ f a) ∧
        ∀ v : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ∃ b ∈ S, ‖f b - y - t • (fderiv ℝ f a) v‖ ≤ ε * t := by
  let μE : Measure E := Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ)
  let D : Set E := {a | ∀ v : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (S ∩ closedBall (a + t • v) (ε * t)).Nonempty}
  have hden : ∀ᵐ a ∂μE.restrict S, a ∈ D :=
    Measure.ae_eventually_nonempty_inter_closedBall_add_smul μE S
  have hnull : μE (Dᶜ ∩ S) = 0 :=
    Measure.measure_inter_eq_zero_of_restrict (ae_iff.mp hden)
  have himage : (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
      (f '' (Dᶜ ∩ S)) = 0 := by
    apply le_antisymm _ (by positivity)
    calc
      _ ≤ (C : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * μE (Dᶜ ∩ S) :=
        hf.hausdorffMeasure_image_le (Nat.cast_nonneg _) _
      _ = 0 := by rw [hnull, mul_zero]
  have hout : ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      y ∉ f '' (Dᶜ ∩ S) := by
    apply ae_iff.mpr
    exact measure_mono_null (fun y hy => not_not.mp hy) himage
  filter_upwards [hf.ae_all_preimages_injective_fderiv, hout] with y hy houty
  intro a haS hay
  obtain ⟨hdiff, hinj⟩ := hy a hay
  have haD : a ∈ D := by
    by_contra h
    exact houty ⟨a, ⟨h, haS⟩, hay⟩
  refine ⟨hdiff, hinj, ?_⟩
  intro v ε hε
  simpa only [hay] using
    eventually_image_point_approximates_derivative hf hdiff.hasFDerivAt haD v hε

/-- Existential form retaining the actual parameter point and its derivative. -/
theorem LipschitzWith.ae_exists_full_rank_preimage_with_image_samples
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) (S : Set E) :
    ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      y ∈ f '' S → ∃ a ∈ S, f a = y ∧ DifferentiableAt ℝ f a ∧
        Function.Injective (fderiv ℝ f a) ∧
        ∀ v : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ∃ b ∈ S, ‖f b - y - t • (fderiv ℝ f a) v‖ ≤ ε * t := by
  filter_upwards [hf.ae_all_preimages_with_image_samples S] with y hy
  rintro ⟨a, ha, hay⟩
  exact ⟨a, ha, hay, hy a ha hay⟩

/-- One preimage and therefore one derivative plane works simultaneously for
every member of a countable collection of actual spatial sample sets. The
sets may be nonmeasurable; no representative or preimage is reselected per set. -/
theorem LipschitzWith.ae_all_preimages_with_countable_image_samples
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) (G : ℕ → Set F) :
    ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      ∀ a : E, f a = y → DifferentiableAt ℝ f a ∧
        Function.Injective (fderiv ℝ f a) ∧
        ∀ j : ℕ, y ∈ G j → ∀ v : E, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ b : E, f b ∈ G j ∧
            ‖f b - y - t • (fderiv ℝ f a) v‖ ≤ ε * t := by
  have hall := ae_all_iff.mpr fun j =>
    hf.ae_all_preimages_with_image_samples (f ⁻¹' G j)
  filter_upwards [hf.ae_all_preimages_injective_fderiv, hall] with y hy hsets
  intro a hay
  refine ⟨(hy a hay).1, (hy a hay).2, ?_⟩
  intro j hyG v ε hε
  have haG : a ∈ f ⁻¹' G j := by simpa only [mem_preimage, hay] using hyG
  exact (hsets j a haG hay).2.2 v ε hε

/-- Every finite collection of vectors in the same full-rank derivative range
is realized simultaneously, to arbitrary relative accuracy, by actual points
of the image subset. In particular one may use an orthonormal frame when the
target is Euclidean. No sequence or frame-dependent null set is introduced. -/
theorem LipschitzWith.ae_exists_full_rank_image_finite_samples
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) (S : Set E) :
    ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      y ∈ f '' S → ∃ P : Submodule ℝ F, Module.finrank ℝ P = Module.finrank ℝ E ∧
        ∀ (e : Fin (Module.finrank ℝ E) → F), (∀ j, e j ∈ P) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
            ∃ z : Fin (Module.finrank ℝ E) → F,
              (∀ j, z j ∈ f '' S) ∧ (∀ j, ‖z j - y - t • e j‖ ≤ ε * t) := by
  classical
  filter_upwards [hf.ae_exists_full_rank_preimage_with_image_samples S] with y hy
  intro hyS
  obtain ⟨a, _, _, _, hinj, hsamples⟩ := hy hyS
  let A := fderiv ℝ f a
  refine ⟨LinearMap.range A.toLinearMap, LinearMap.finrank_range_of_inj hinj, ?_⟩
  intro e he ε hε
  change ∀ j, ∃ v : E, A v = e j at he
  choose v hv using he
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ j, ∃ b ∈ S, ‖f b - y - t • e j‖ ≤ ε * t := by
    apply Filter.eventually_all.mpr
    intro j
    have hj := hsamples (v j) ε hε
    change ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ b ∈ S, ‖f b - y - t • A (v j)‖ ≤ ε * t at hj
    simpa only [hv j] using hj
  filter_upwards [hall] with t ht
  choose b hbS hb using ht
  exact ⟨fun j => f (b j), fun j => ⟨b j, hbS j, rfl⟩, hb⟩

end

end
