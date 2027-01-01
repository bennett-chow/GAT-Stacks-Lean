/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ParametrizationRectifiability
import HarmonicMaps.MeasureTheory.SphericalHausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import HarmonicMaps.MeasureTheory.SharpSphericalImage

/-!
# Spherical mass of actual full-Dini sublevels

The same actual parametrization controls both forward distances on a level
and inverse distances from that level to an arbitrary actual carrier center.
The arbitrary-center bound retains its raw unit-ball coefficient. The centered
bound uses exact intrinsic spherical normalization and radius r, including
rank zero and zero cutoff. The upper integration endpoint remains two.
Source: Chow--Jiang--Naber, working revision2026-10-26-v74, Chapter6,
`c:reifenberg:full_dini_sublevel_mass` and
`p:reifenberg:sharp_centered_dini_sublevels`.
-/
open Set Metric MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The level hypothesis concerns the extended full integral, even at cutoff
zero. Only the positive pair-tail is converted to an ordinary integral. -/
private theorem dist_parameters_le_of_full_dini_level
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S)
      (e : EuclideanSpace ℝ (Fin k) ≃ₜ range (d.limitMap hF)),
      (∀ u, (e u : E) = d.limitMap hF (a u)) → ∀ (B : ℝ≥0) u v,
      (e u : E) ∈ ball (0 : E) 1 → (e v : E) ∈ ball (0 : E) 1 →
      (∫⁻ s in Icc (c (e u : E)) 2,
        coherenceError (ball 0 1) c L (e u : E) s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B →
      let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
        128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
      dist u v ≤ Real.exp (C * ((δ : ℝ) + B)) * dist (e u : E) (e v : E) := by
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro a e he B u v hu hv hB
  let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    have hG : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
      unfold graphBound
      calc
        1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right zero_le
    have hd : δ ≤ graphBound M₁ M₂ * δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hG (show 0 ≤ δ from zero_le)
    have hsR : (δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hd.trans hsmall
    exact hsR.trans (by norm_num)
  by_cases huv : u = v
  · subst v
    simp only [dist_self, mul_zero, le_refl]
  have hell : 0 < dist (e u : E) (e v : E) := by
    apply dist_pos.mpr
    intro hh
    exact huv (e.injective (Subtype.ext hh))
  let R := max (dist (e u : E) (e v : E)) (max (c (e u : E)) (c (e v : E)))
  have hR : 0 < R := hell.trans_le (le_max_left _ _)
  have hcR : c (e u : E) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  let D := ∫ s in Icc R 2,
    (coherenceError (ball 0 1) c L (e u : E) s ((10 : ℝ) ^ 13)).toReal ^ 2 / s
  have hD : D ≤ (B : ℝ) := by
    have hsub : Icc R 2 ⊆ Icc (c (e u : E)) 2 :=
      fun _ hs => ⟨hcR.trans hs.1, hs.2⟩
    have ht := (lintegral_mono_set hsub (f := fun s =>
      coherenceError (ball 0 1) c L (e u : E) s ((10 : ℝ) ^ 13) ^ 2)
      (μ := volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))).trans hB
    rw [hF.lintegral_sq_coherenceError_eq_ofReal_integral hδ hu
      (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 13) le_rfl hR hcR] at ht
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp ht
  have hb := (d.dist_euclidean_parametrization_exp_bounds hF hsmall hquad
    a e he u v hu hv huv).1
  change Real.exp (-C * ((δ : ℝ) + D)) * dist u v ≤ dist (e u : E) (e v : E) at hb
  have hi : Real.exp (-(C * ((δ : ℝ) + B))) * dist u v ≤
      dist (e u : E) (e v : E) := by
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hD hC]
  calc
    dist u v = Real.exp (C * ((δ : ℝ) + B)) *
        (Real.exp (-(C * ((δ : ℝ) + B))) * dist u v) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (C * ((δ : ℝ) + B)) * dist (e u : E) (e v : E) :=
      mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le

variable [MeasurableSpace E] [BorelSpace E]

/-- Local spherical mass of a full-Dini sublevel of the actual limit carrier.
The constant retains the raw Euclidean Hausdorff normalization. The whole ball
lies in the original family domain. Rank zero and zero cutoffs are included. -/
theorem sphericalHausdorffMeasure_limitMap_dini_level_le
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    {x : E} {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (B : ℝ≥0) :
    let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C * ((δ : ℝ) + B)))
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) 2, coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B}) ≤
      (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (2 * r) ^ k *
        (Measure.hausdorffMeasure (k : ℝ) :
          Measure (EuclideanSpace ℝ (Fin k))) (ball 0 1) := by
  classical
  let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C * ((δ : ℝ) + B)))
  have hΛ : (Λ : ℝ) = Real.exp (C * ((δ : ℝ) + B)) :=
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hΛpos : 0 < (Λ : ℝ) := by rw [hΛ]; exact Real.exp_pos _
  let I : E → ℝ≥0∞ := fun y => ∫⁻ s in Icc (c y) 2,
    coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let T := range (d.limitMap hF) ∩ ball x r ∩ {y | I y ≤ B}
  let ν : Measure (EuclideanSpace ℝ (Fin k)) := Measure.hausdorffMeasure (k : ℝ)
  change (Measure.sphericalHausdorffMeasure k : Measure E) T ≤
    (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (2 * r) ^ k * ν (ball 0 1)
  by_cases hT : T.Nonempty
  · obtain ⟨a, _ha0, _ha, _hemb, _hrange, e, he, _hext⟩ :=
      d.exists_limitMap_euclidean_parametrization hF hsmall
    let f : EuclideanSpace ℝ (Fin k) → E := fun u => (e u : E)
    let U := f ⁻¹' T
    have himage : f '' U = T := by
      apply Set.Subset.antisymm (image_preimage_subset _ _) ?_
      intro y hy
      let u := e.symm ⟨y, hy.1.1⟩
      have hfu : f u = y := by simp only [f, u, e.apply_symm_apply]
      exact ⟨u, by change f u ∈ T; rwa [hfu], hfu⟩
    have hlip : LipschitzOnWith Λ f U :=
      (d.lipschitzOnWith_euclidean_parametrization_of_dini_level
        hF hsmall hquad a e he B).mono fun u hu => ⟨hball hu.1.2, hu.2⟩
    obtain ⟨y₀, hy₀⟩ := hT
    let u₀ := e.symm ⟨y₀, hy₀.1.1⟩
    have hfu₀ : f u₀ = y₀ := by simp only [f, u₀, e.apply_symm_apply]
    have hU : U ⊆ ball u₀ (2 * (Λ : ℝ) * r) := by
      intro u hu
      have hinv := d.dist_parameters_le_of_full_dini_level hF hsmall hquad
        a e he B u u₀ (hball hu.1.2)
        (by change f u₀ ∈ ball (0 : E) 1; rw [hfu₀]; exact hball hy₀.1.2) hu.2
      change dist u u₀ ≤ Real.exp (C * ((δ : ℝ) + B)) * dist (f u) (f u₀) at hinv
      rw [← hΛ] at hinv
      have hdist : dist (f u) (f u₀) < 2 * r := by
        calc
          dist (f u) (f u₀) ≤ dist (f u) x + dist x (f u₀) := dist_triangle _ _ _
          _ < r + r := add_lt_add hu.1.2 (by
            rw [hfu₀, dist_comm]
            exact hy₀.1.2)
          _ = 2 * r := by ring
      change dist u u₀ < 2 * (Λ : ℝ) * r
      calc
        dist u u₀ ≤ (Λ : ℝ) * dist (f u) (f u₀) := hinv
        _ < (Λ : ℝ) * (2 * r) := mul_lt_mul_of_pos_left hdist hΛpos
        _ = 2 * (Λ : ℝ) * r := by ring
    have hscale : ν (ball u₀ (2 * (Λ : ℝ) * r)) =
        ENNReal.ofReal ((2 * (Λ : ℝ) * r) ^ k) * ν (ball 0 1) := by
      simpa only [ν, finrank_euclideanSpace_fin] using
        (Measure.hausdorffMeasure
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) :
            Measure (EuclideanSpace ℝ (Fin k))).addHaar_ball_of_pos u₀
              (show 0 < 2 * (Λ : ℝ) * r by positivity)
    calc
      (Measure.sphericalHausdorffMeasure k : Measure E) T ≤
          (Measure.hausdorffMeasure (k : ℝ) : Measure E) T :=
        Measure.sphericalHausdorffMeasure_le_hausdorffMeasure k T
      _ = (Measure.hausdorffMeasure (k : ℝ) : Measure E) (f '' U) := by rw [himage]
      _ ≤ (Λ : ℝ≥0∞) ^ k * ν U := by
        simpa only [ENNReal.rpow_natCast] using
          hlip.hausdorffMeasure_image_le (Nat.cast_nonneg k)
      _ ≤ (Λ : ℝ≥0∞) ^ k * ν (ball u₀ (2 * (Λ : ℝ) * r)) :=
        mul_le_mul_right (measure_mono hU) _
      _ = (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal (2 * r) ^ k * ν (ball 0 1) := by
        rw [hscale, show 2 * (Λ : ℝ) * r = (Λ : ℝ) * (2 * r) by ring,
          ENNReal.ofReal_pow (mul_nonneg Λ.coe_nonneg (by positivity)),
          ENNReal.ofReal_mul Λ.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          mul_pow, Nat.two_mul, pow_add]
        simp only [mul_assoc, mul_left_comm, mul_comm]
  · rw [Set.not_nonempty_iff_eq_empty.mp hT, measure_empty]
    exact zero_le

/-- Sharp spherical mass of a full-Dini sublevel in a ball centered on the
actual limit carrier. The center need not satisfy the Dini level bound. The
same full integral through radius two, rank zero, and zero cutoffs are retained. -/
theorem sphericalHausdorffMeasure_limitMap_dini_level_le_of_mem_range
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    {x : E} (hx : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (B : ℝ≥0) :
    let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C * ((δ : ℝ) + B)))
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) 2, coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B}) ≤
      (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k := by
  classical
  let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C * ((δ : ℝ) + B)))
  have hΛ : (Λ : ℝ) = Real.exp (C * ((δ : ℝ) + B)) :=
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hΛpos : 0 < (Λ : ℝ) := by rw [hΛ]; exact Real.exp_pos _
  let I : E → ℝ≥0∞ := fun y => ∫⁻ s in Icc (c y) 2,
    coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let T := range (d.limitMap hF) ∩ ball x r ∩ {y | I y ≤ B}
  change (Measure.sphericalHausdorffMeasure k : Measure E) T ≤
    (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k
  obtain ⟨a, _ha0, _ha, _hemb, _hrange, e, he, _hext⟩ :=
    d.exists_limitMap_euclidean_parametrization hF hsmall
  let f : EuclideanSpace ℝ (Fin k) → E := fun u => (e u : E)
  let U := f ⁻¹' T
  have himage : f '' U = T := by
    apply Set.Subset.antisymm (image_preimage_subset _ _) ?_
    intro y hy
    let u := e.symm ⟨y, hy.1.1⟩
    have hfu : f u = y := by simp only [f, u, e.apply_symm_apply]
    exact ⟨u, by change f u ∈ T; rwa [hfu], hfu⟩
  have hlip : LipschitzOnWith Λ f U :=
    (d.lipschitzOnWith_euclidean_parametrization_of_dini_level
      hF hsmall hquad a e he B).mono fun u hu => ⟨hball hu.1.2, hu.2⟩
  let u₀ := e.symm ⟨x, hx⟩
  have hfu₀ : f u₀ = x := by simp only [f, u₀, e.apply_symm_apply]
  have hx₁ : x ∈ ball (0 : E) 1 := hball (mem_ball_self hr)
  have hU : U ⊆ ball u₀ ((Λ : ℝ) * r) := by
    intro u hu
    have hinv := d.dist_parameters_le_of_full_dini_level hF hsmall hquad
      a e he B u u₀ (hball hu.1.2)
      (by change f u₀ ∈ ball (0 : E) 1; rw [hfu₀]; exact hx₁) hu.2
    change dist u u₀ ≤ Real.exp (C * ((δ : ℝ) + B)) * dist (f u) (f u₀) at hinv
    rw [← hΛ] at hinv
    have hdist : dist (f u) (f u₀) < r := by
      rw [hfu₀]
      exact hu.1.2
    change dist u u₀ < (Λ : ℝ) * r
    exact hinv.trans_lt (mul_lt_mul_of_pos_left hdist hΛpos)
  have hscale :
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin k)))
          (ball u₀ ((Λ : ℝ) * r)) = ENNReal.ofReal ((Λ : ℝ) * r) ^ k := by
    simpa only [finrank_euclideanSpace_fin] using
      Measure.sphericalHausdorffMeasure_ball u₀ (mul_pos hΛpos hr)
  calc
    (Measure.sphericalHausdorffMeasure k : Measure E) T =
        (Measure.sphericalHausdorffMeasure k : Measure E) (f '' U) := by rw [himage]
    _ ≤ (Λ : ℝ≥0∞) ^ k *
        (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin k))) U := by
      simpa only [finrank_euclideanSpace_fin] using
        hlip.sphericalHausdorffMeasure_image_le
    _ ≤ (Λ : ℝ≥0∞) ^ k *
        (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin k)))
          (ball u₀ ((Λ : ℝ) * r)) := mul_le_mul_right (measure_mono hU) _
    _ = (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k := by
      rw [hscale, ENNReal.ofReal_mul Λ.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        mul_pow, Nat.two_mul, pow_add]
      simp only [mul_assoc]


end Reifenberg.CutoffData
end
