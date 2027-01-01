/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import HarmonicMaps.MeasureTheory.LipschitzImageDensity

/-!
# Actual samples along a prescribed sequence of positive scales
-/

section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section

/-- Every-small-scale relative approximation produces actual points along any
prescribed positive sequence tending to zero. No subsequence is selected. -/
theorem Metric.exists_seq_mem_tendsto_slope_of_relative_approximation
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} {x v : F}
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ z ∈ S, ‖z - x - t • v‖ ≤ ε * t)
    (r : ℕ → ℝ) (hrpos : ∀ i, 0 < r i) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ z : ℕ → F, (∀ i, z i ∈ S) ∧
      Tendsto (fun i => (r i)⁻¹ • (z i - x)) atTop (𝓝 v) := by
  classical
  have hS : S.Nonempty := by
    obtain ⟨t, z, hz, _⟩ := (happrox 1 zero_lt_one).exists
    exact ⟨z, hz⟩
  have hex (i : ℕ) : ∃ z ∈ S,
      dist (x + r i • v) z < infDist (x + r i • v) S + (r i) ^ 2 := by
    apply (infDist_lt_iff hS).mp
    exact lt_add_of_pos_right _ (pow_pos (hrpos i) 2)
  choose z hzS hz using hex
  refine ⟨z, hzS, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hrGT : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hrpos⟩
  have happ := hrGT.eventually (happrox (ε / 2) (half_pos hε))
  have hsmall : ∀ᶠ i in atTop, r i < ε / 2 :=
    hr.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [happ, hsmall] with i hi hri
  obtain ⟨b, hbS, hb⟩ := hi
  have hinf : infDist (x + r i • v) S ≤ (ε / 2) * r i := by
    calc
      _ ≤ dist (x + r i • v) b := infDist_le_dist_of_mem hbS
      _ = ‖b - x - r i • v‖ := by
        rw [dist_comm, dist_eq_norm]
        congr 1
        abel
      _ ≤ _ := hb
  have hnear : dist (x + r i • v) (z i) < ε * r i := by
    calc
      _ < infDist (x + r i • v) S + (r i) ^ 2 := hz i
      _ ≤ (ε / 2) * r i + (r i) ^ 2 := add_le_add hinf le_rfl
      _ < ε * r i := by nlinarith [mul_lt_mul_of_pos_right hri (hrpos i)]
  have heq : (r i)⁻¹ • (z i - x - r i • v) = (r i)⁻¹ • (z i - x) - v := by
    rw [smul_sub, inv_smul_smul₀ (hrpos i).ne']
  calc
    dist ((r i)⁻¹ • (z i - x)) v = ‖(r i)⁻¹ • (z i - x) - v‖ :=
      dist_eq_norm _ _
    _ = ‖(r i)⁻¹ • (z i - x - r i • v)‖ := congrArg norm heq.symm
    _ = (r i)⁻¹ * ‖z i - x - r i • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrpos i).le)]
    _ = (r i)⁻¹ * dist (x + r i • v) (z i) := by
      congr 1
      rw [dist_comm, dist_eq_norm]
      congr 1
      abel
    _ < (r i)⁻¹ * (ε * r i) := mul_lt_mul_of_pos_left hnear (inv_pos.mpr (hrpos i))
    _ = ε := by
      rw [mul_left_comm, inv_mul_cancel₀ (hrpos i).ne', mul_one]

/-- One actual chart preimage and its derivative plane supply frames in every
member of a countable collection of spatial sets along EVERY prescribed
positive scale sequence. The samples belong to the same chosen set at all
indices; only their normalized slopes are asymptotic. -/
theorem LipschitzWith.ae_all_preimages_with_prescribed_scale_samples
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) (G : ℕ → Set F) :
    ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      ∀ a : E, f a = y → DifferentiableAt ℝ f a ∧
        Function.Injective (fderiv ℝ f a) ∧
        ∀ j : ℕ, y ∈ G j →
          ∀ e : Fin (Module.finrank ℝ E) → F,
            (∀ l, e l ∈ LinearMap.range (fderiv ℝ f a).toLinearMap) →
          ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
            ∃ z : ℕ → Fin (Module.finrank ℝ E) → F,
              (∀ i l, z i l ∈ G j) ∧
              ∀ l, Tendsto (fun i => (r i)⁻¹ • (z i l - y)) atTop (𝓝 (e l)) := by
  classical
  filter_upwards [hf.ae_all_preimages_with_countable_image_samples G] with y hy
  intro a hay
  obtain ⟨hdiff, hinj, hsamples⟩ := hy a hay
  refine ⟨hdiff, hinj, ?_⟩
  intro j hyG e he r hrpos hr
  change ∀ l, ∃ v : E, (fderiv ℝ f a) v = e l at he
  choose v hv using he
  have happ (l : Fin (Module.finrank ℝ E)) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ z ∈ G j, ‖z - y - t • e l‖ ≤ ε * t := by
    intro ε hε
    filter_upwards [hsamples j hyG (v l) ε hε] with t ht
    obtain ⟨b, hbG, hb⟩ := ht
    exact ⟨f b, hbG, by simpa only [hv l] using hb⟩
  choose z hz hlim using fun l =>
    Metric.exists_seq_mem_tendsto_slope_of_relative_approximation (happ l) r hrpos hr
  exact ⟨fun i l => z l i, fun i l => hz l i, hlim⟩

end

end
