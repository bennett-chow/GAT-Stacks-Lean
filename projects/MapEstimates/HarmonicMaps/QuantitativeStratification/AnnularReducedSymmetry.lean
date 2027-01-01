/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.WholeWindowSymmetry
import HarmonicMaps.QuantitativeStratification.EnlargedAnnularFamily
import HarmonicMaps.QuantitativeStratification.AnnularLimit
import HarmonicMaps.QuantitativeStratification.AnnularPositiveSymmetry
import HarmonicMaps.QuantitativeStratification.SymmetryReducedBand
import HarmonicMaps.QuantitativeStratification.SymmetryCenterChange
import HarmonicMaps.QuantitativeStratification.WindowedAnnularEndpoint

/-!
# All radii above the reduced annular cutoff

Fallback and fine-cutoff nonsymmetry use one enlarged selected family and its
actual limit, on the true translated and doubled source. The stronger outer
nonsymmetry tolerance is explicit. No annular covering or packing is asserted.

Source: Chow–Jiang–Naber, Chapter9,
`p:annular_decomp:constructed_all_radii`, working revision2026-10-25-v58.
The bounded-window sibling corresponds to working revision2026-10-25-v70,
Chapter9, `p:annular_decomp:interior_window_joint`. Both public constructions
retain their distinct good-radius predicates and the same actual data within
each construction.

The shared normal-shift endpoint and joint Gram parameters correspond to
working v87, Chapter9, `p:annular_decomp:gram_window_joint`. They retain
the original Good deficit, selected fine score and normal shift separately.

-/

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem reduced_band_translation_energy
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (a : E) (s : ℝ) :
    (∫ y in ball (0 : E) s, weakEnergyDensity
      (fun j => (hu j).compAddSmul a (by norm_num : (1 : ℝ) ≠ 0)) y) =
      ∫ y in ball a s, weakEnergyDensity hu y := by
  have hpre : (fun y : E => a + (1 : ℝ) • y) ⁻¹' ball a s = ball 0 s := by
    simpa only [smul_zero, add_zero, one_mul] using
      Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 1) s
  simp_rw [weakEnergyDensity_compAddSmul]
  simp only [one_pow, one_mul]
  rw [← hpre, integral_comp_add_smul volume (weakEnergyDensity hu) a
    (by norm_num : (1 : ℝ) ≠ 0)]
  simp only [one_pow, inv_one, abs_one, one_smul]

private theorem reduced_band_preimage_ten (a : E) :
    (fun y : E => a + (1 : ℝ) • y) ⁻¹' ball a 10 = ball 0 10 := by
  simpa only [smul_zero, add_zero, one_mul] using
    Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 1) 10

private theorem reduced_band_translated_ball (a : E) (hball : ball a 10 ⊆ Ω) :
    ball (0 : E) 10 ⊆ (fun y : E => a + (1 : ℝ) • y) ⁻¹' Ω := by
  rw [← reduced_band_preimage_ten a]
  exact preimage_mono hball

private def reducedBandTranslatedWitness
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (a : E)
    (hball : ball a 10 ⊆ Ω) (j : Fin n) :
    MemW1pWitness 2 (fun y => u (a + (1 : ℝ) • y) j) (ball (0 : E) 10) :=
  MemW1pWitness.restrict isOpen_ball (reduced_band_translated_ball a hball)
    ((hu j).compAddSmul a (by norm_num : (1 : ℝ) ≠ 0))

private theorem reduced_band_translated_stationary
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (hΩ : MeasurableSet Ω)
    (a : E) (hball : ball a 10 ⊆ Ω) (h : IsDomainStationary hu) :
    IsDomainStationary (reducedBandTranslatedWitness hu a hball) := by
  exact (h.compAddSmul a (by norm_num : (1 : ℝ) ≠ 0)).restrict
    (hΩ.preimage (by fun_prop)) isOpen_ball (reduced_band_translated_ball a hball)

private theorem reduced_band_translated_score
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (a : E)
    (hball : ball a 10 ⊆ Ω) (P : Submodule ℝ E) (x : E) (s : ℝ) :
    weakSymmetryEnergy (reducedBandTranslatedWitness hu a hball) P x s =
      weakSymmetryEnergy hu P (a + x) s := by
  change weakSymmetryEnergy (fun j => (hu j).compAddSmul a
    (by norm_num : (1 : ℝ) ≠ 0)) P x s = _
  simpa only [one_smul, one_mul] using
    weakSymmetryEnergy_compAddSmul hu P a x (by norm_num : (0 : ℝ) < 1) s

private theorem reduced_band_translated_radial
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (a : E)
    (hball : ball a 10 ⊆ Ω) :
    (∫ y in ball (0 : E) 10,
      ‖weakDifferential (reducedBandTranslatedWitness hu a hball) y y‖ ^ 2) =
      ∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2 := by
  change (∫ y in ball (0 : E) 10, ‖weakDifferential (fun j =>
    (hu j).compAddSmul a (by norm_num : (1 : ℝ) ≠ 0)) y y‖ ^ 2) = _
  simpa only [Real.one_rpow, one_mul] using
    integral_radial_weakEnergy_blowup hu a (by norm_num : (0 : ℝ) < 1) 10

/-- The actual fourfold limit has no extra symmetry at fallback radii, with
an explicit factor-three global tolerance gap. The normal residual is derived
from the SAME normalized family and fallback plane. The threshold precedes
all target dimensions, maps, anchors, ranks and selected data. -/
theorem exists_pos_not_isQuantitativelySymmetric_on_fourfold_fallback
    (Λ : ℝ) {τv ε : ℝ} (hτv : 0 < τv) (hτv2 : τv < 2) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d))
        (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ)
        (Good : EuclideanSpace ℝ (Fin d) → ℝ → Prop)
        {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
        (L : EuclideanSpace ℝ (Fin d) → ℝ →
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
        (D : Reifenberg.CutoffData (fun z =>
          witnessRadiusEnvelope (1 / 2) τv Good (P : Set E) ((2 : ℝ) • z) / 2) M₁ M₂)
        (hF : IsReifenbergSubspaceFamily k Δ (fun z =>
          witnessRadiusEnvelope (1 / 2) τv Good (P : Set E) ((2 : ℝ) • z) / 2)
          (fun z r => (L ((2 : ℝ) • z) (2 * r)).map
            (AffineMap.homothety (0 : E) (1 / 2)))),
      IsDomainStationary hu → a ∈ ball o 1 →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε) a 10 →
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ z r, τv ≤ r → L z r = P.toAffineSubspace) →
      4 * ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) * τv ≤ η →
      ∀ (x : E) (r : ℝ), ‖x - a‖ < 4 →
        (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) →
        2 * τv ≤ r → r ≤ 4 →
        ¬ IsQuantitativelySymmetric hu (k + 1) ε x r := by
  obtain ⟨η, hη, htransfer⟩ :=
    exists_pos_weakSymmetryEnergy_whole_ball_threshold (d := d) Λ
      (τ := 2 * τv) (ε := ε) (by positivity) hε
  refine ⟨η, hη, ?_⟩
  intro n u o hu a P k Good M₁ M₂ Δ L D hF hstationary ha henergy
    hscore hrad houter hsmall hfallback hnormalBudget x r hx hxrange hrlo hrhi hinner
  have h10 : ball a 10 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have ha' : dist a o < 1 := ha
    linarith only [ha']
  let hv := reducedBandTranslatedWitness hu a h10
  have hvstationary : IsDomainStationary hv :=
    reduced_band_translated_stationary hu measurableSet_ball a h10 hstationary
  have hEeq : (∫ y in ball (0 : E) 10, weakEnergyDensity hv y) =
      ∫ y in ball a 10, weakEnergyDensity hu y :=
    reduced_band_translation_energy hu a 10
  have hE : (∫ y in ball (0 : E) 10, weakEnergyDensity hv y) ≤ Λ := by
    rw [hEeq]
    exact (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Eventually.of_forall fun _ hy => h10 hy)).trans henergy
  have hscore' : weakSymmetryEnergy hv P 0 4 < η := by
    simpa only [hv, reduced_band_translated_score, add_zero] using hscore
  have hrad' : (∫ y in ball (0 : E) 10,
      ‖weakDifferential hv y y‖ ^ 2) < η := by
    simpa only [hv, reduced_band_translated_radial] using hrad
  have hw : (1 / 2 : ℝ) • (x - a) ∈ ball (0 : E) 2 := by
    rw [mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hx]
  have hwRange : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (x - a)) ∈
      range (D.limitMap hF) := by
    simpa only [smul_smul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      using hxrange
  have hoff := D.normal_offset_le_twice_cap_on_normalized_limit Good P hF hsmall
    hτv hτv2 hfallback hwRange hw
  rw [map_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hoff
  have hnormal : ‖Pᗮ.starProjection (x - a)‖ ≤ η := by
    linarith only [hoff, hnormalBudget]
  obtain ⟨_, _hinnerball, Q, hQ, hinnerScore⟩ := hinner
  have hcenter : a + (x - a) = x := by abel
  have hinner' : weakSymmetryEnergy hv Q (x - a) r ≤ ε := by
    simpa only [hv, reduced_band_translated_score, hcenter] using hinnerScore.le
  have hh := htransfer n (fun y => u (a + (1 : ℝ) • y)) hv P Q (x - a) r
    hvstationary hE hscore' hrad' hx.le hnormal hrlo hrhi hinner'
  have hh' : weakSymmetryEnergy hu Q a 10 < 3 * ε := by
    simpa only [hv, reduced_band_translated_score, add_zero] using hh
  exact houter ⟨by norm_num, h10, Q, hQ, hh'⟩

end DeGiorgi


namespace DeGiorgi
section
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem reduced_band_symmetry_tolerance_mono
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {k : ℕ} {x : (EuclideanSpace ℝ (Fin d))} {r ε ε' : ℝ}
    (h : IsQuantitativelySymmetric hu k ε x r) (hε : ε ≤ ε') :
    IsQuantitativelySymmetric hu k ε' x r := by
  obtain ⟨hr, hb, P, hP, hs⟩ := h
  exact ⟨hr, hb, P, hP, hs.trans_le hε⟩

private theorem reduced_band_source_eq_ball (o a : (EuclideanSpace ℝ (Fin d))) :
    (fun y : (EuclideanSpace ℝ (Fin d)) => a + (2 : ℝ) • y) ⁻¹' ball o 20 =
      ball ((1 / 2 : ℝ) • (o - a)) 10 := by
  have hc : a + (2 : ℝ) • ((1 / 2 : ℝ) • (o - a)) = o := by
    simp only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    abel
  simpa only [hc, show (2 : ℝ) * 10 = 20 by norm_num] using
    Metric.preimage_add_smul_ball a ((1 / 2 : ℝ) • (o - a))
      (by norm_num : (0 : ℝ) < 2) 10

private theorem reduced_band_rescaled_energy
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a : (EuclideanSpace ℝ (Fin d))) :
    (∫ y in (fun y : (EuclideanSpace ℝ (Fin d)) => a + (2 : ℝ) • y) ⁻¹' Ω,
      weakEnergyDensity (fun j => (hu j).compAddSmul a
        (by norm_num : (2 : ℝ) ≠ 0)) y) =
      (2 : ℝ) ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y := by
  simp_rw [weakEnergyDensity_compAddSmul]
  rw [integral_const_mul, integral_comp_add_smul volume (weakEnergyDensity hu) a
    (by norm_num : (2 : ℝ) ≠ 0), finrank_euclideanSpace_fin, smul_eq_mul]
  rw [abs_of_pos (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) d)),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two, Real.rpow_natCast]
  ring

end

/-- Internal selection of the two actual stopping predicates; no certificate
or desired conclusion is stored in this selector. -/
private def reducedJointGood (bounded : Bool)
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (D : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (g ε M : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ → Prop :=
  match bounded with
  | false => annularGoodRadius hu D k g ε M
  | true => windowedAnnularGoodRadius hu D 1 k g ε M

private theorem reduced_joint_good_mem
    {bounded : Bool} {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω}
    {D : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ} {g ε M q : ℝ}
    {z : EuclideanSpace ℝ (Fin d)}
    (hg : reducedJointGood bounded hu D k g ε M z q) : z ∈ D := by
  cases bounded with
  | false => exact hg.1
  | true => exact hg.1

private theorem reduced_joint_symmetry_engine (bounded : Bool)
    {d : ℕ} (hd : 0 < d) (Λ : ℝ) {εann : ℝ} (hεann : 0 < εann) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d))
        (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ)
        (M g σ ξ β δann : ℝ),
      have hv : ∀ j : Fin n, MemW1pWitness 2
        (fun y : EuclideanSpace ℝ (Fin d) => u (a + (2 : ℝ) • y) j)
        ((fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹' ball o 20) :=
          fun j => (hu j).compAddSmul a two_ne_zero
      have cv : EuclideanSpace ℝ (Fin d) → ℝ := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (reducedJointGood bounded hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun z s => if cv z < s then s
        else min (3 * s / 2) ((s + 1 / (10 : ℝ) ^ 16) / 2)
      ∀ {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
        (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
        (hF : IsReifenbergSubspaceFamily k Δ (fun z => cv ((2 : ℝ) • z) / 2)
          (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
            (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
        (D : Reifenberg.CutoffData (fun z => cv ((2 : ℝ) • z) / 2) M₁ M₂),
      0 ≤ ξ → g ≤ σ → IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P₀ a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      weakSymmetryEnergy hu P₀ a 8 < g →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ z s, 1 / (10 : ℝ) ^ 16 ≤ s → L z s = P₀.toAffineSubspace) →
      (∀ z s, 0 < s → s < 1 / (10 : ℝ) ^ 16 → cv z ≤ s →
        ∃ (y : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
          (v : EuclideanSpace ℝ (Fin d)),
          reducedJointGood bounded hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M y (q z s) ∧
          dist y z < q z s / 2 ∧ q z s ≤ 3 * s / 2 ∧
          Module.finrank ℝ P = k ∧
          weakSymmetryEnergy hv P y ((10 : ℝ) ^ 16 * s) < σ ∧
          v - y ∈ Pᗮ ∧ ‖v - y‖ ≤ ξ * s ∧ L z s = AffineSubspace.mk' v P) →
      4 * ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) /
        (10 : ℝ) ^ 16 ≤ η →
      g ≤ εmid / 4 →
      3 * (4 * (10 : ℝ) ^ 16) ^ d * σ +
        2 * ((((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
            ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) < β →
      (200 : ℝ) ^ d * β ≤ δann →
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) * (100 : ℝ) ^ d *
        Real.sqrt (((2 : ℝ) ^ (2 - (d : ℝ)) * Λ) /
          (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) * Real.sqrt (2 * β) ≤ εann →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), ‖x - a‖ < 4 →
        (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) →
        (2 * cv ((1 / 2 : ℝ) • (x - a))) / 100 < r → r ≤ 4 →
        IsQuantitativelySymmetric hu k δann x r ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) εann x r := by
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let εmid := F * εann
  let ε₀ := (2 : ℝ) ^ (d + 1) * εmid
  let ε₁ := F * ε₀
  have hFone : 1 ≤ F := by
    have hh : 0 ≤ (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d := by positivity
    dsimp only [F]
    linarith only [hh]
  have hεmid : 0 < εmid := mul_pos (lt_of_lt_of_le (by norm_num) hFone) hεann
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hε₁ : 0 < ε₁ := mul_pos (lt_of_lt_of_le (by norm_num) hFone) hε₀
  have ham : εann ≤ εmid := by dsimp only [εmid]; nlinarith only [hFone, hεann]
  have hm0 : εmid ≤ ε₀ := by
    have hh : 1 ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    dsimp only [ε₀]
    nlinarith only [hh, hεmid]
  have h01 : ε₀ ≤ ε₁ := by dsimp only [ε₁]; nlinarith only [hFone, hε₀]
  obtain ⟨η, hη, hfallbackBound⟩ :=
    exists_pos_not_isQuantitativelySymmetric_on_fourfold_fallback (d := d) Λ
      (τv := 1 / (10 : ℝ) ^ 16) (ε := ε₁) (by norm_num) (by norm_num) hε₁
  refine ⟨η, hη, ?_⟩
  intro n u o hu a P₀ k M g σ ξ β δann
  dsimp only
  intro M₁ M₂ Δ L hF D hξ hgσ hstationary ha hP₀ henergy hscore hrad h8 houter
    hsmall hback hfine hnormalBudget hgoodBudget hplaneBudget hpositiveBudget
    htransferBudget x r hx hxrange hrlo hrhi
  let Ωv := (fun y : (EuclideanSpace ℝ (Fin d)) => a + (2 : ℝ) • y) ⁻¹' ball o 20
  let hv := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let Good := reducedJointGood bounded hv (ball (0 : (EuclideanSpace ℝ (Fin d))) 3) k g ε₀ M
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let w := (1 / 2 : ℝ) • (x - a)
  let rv := r / 2
  let Λv := (2 : ℝ) ^ (2 - (d : ℝ)) * Λ
  have hΩv : MeasurableSet Ωv := measurableSet_ball.preimage (by fun_prop)
  have hΩvb : Bornology.IsBounded Ωv := by
    rw [show Ωv = ball ((1 / 2 : ℝ) • (o - a)) 10 from reduced_band_source_eq_ball o a]
    exact isBounded_ball
  have hvstationary : IsDomainStationary hv :=
    hstationary.compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  have ha8 : ball a 8 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have ha' : dist a o < 1 := ha
    linarith only [ha']
  have h4v : ball (0 : (EuclideanSpace ℝ (Fin d))) 4 ⊆ Ωv := by
    have hh : (fun y : (EuclideanSpace ℝ (Fin d)) => a + (2 : ℝ) • y) ⁻¹' ball a 8 = ball 0 4 := by
      simpa only [smul_zero, add_zero, show (2 : ℝ) * 4 = 8 by norm_num] using
        Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) 4
    rw [← hh]
    exact preimage_mono ha8
  have hglobalv : weakSymmetryEnergy hv P₀ 0 4 < σ := by
    have hh := weakSymmetryEnergy_compAddSmul hu P₀ a 0
      (by norm_num : (0 : ℝ) < 2) 4
    simpa only [hv, hh, smul_zero, add_zero,
      show (2 : ℝ) * 4 = 8 by norm_num] using h8.trans_le hgσ
  have hEv : (∫ y in Ωv, weakEnergyDensity hv y) ≤ Λv := by
    rw [reduced_band_rescaled_energy hu a]
    exact mul_le_mul_of_nonneg_left henergy (Real.rpow_nonneg (by norm_num) _)
  have hw : w ∈ ball (0 : (EuclideanSpace ℝ (Fin d))) 2 := by
    rw [mem_ball, dist_zero_right]
    dsimp only [w]
    rw [norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hx]
  have hwrange : (1 / 2 : ℝ) • w ∈ range (D.limitMap hF) := by
    simpa only [w, smul_smul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      using hxrange
  have hc0 : 0 ≤ cv w := witnessRadiusEnvelope_nonneg _ _ _ _ _
  have hcap : cv w ≤ 1 / (10 : ℝ) ^ 16 :=
    D.physical_witnessRadiusEnvelope_le_cap_on_normalized_limit Good P₀ hF
      hsmall (by norm_num) hback hwrange hw
  have hrv : 0 < rv := by
    change (2 * cv w) / 100 < r at hrlo
    dsimp only [rv]
    linarith only [hrlo, hc0]
  have hrv2 : rv ≤ 2 := by dsimp only [rv]; linarith only [hrhi]
  have hrband : cv w / 100 < rv := by
    change (2 * cv w) / 100 < r at hrlo
    dsimp only [rv]
    linarith only [hrlo]
  have hcenter : a + (2 : ℝ) • w = x := by
    dsimp only [w]
    rw [smul_smul]
    norm_num only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    abel
  have hsymmetry (j : ℕ) (ε s : ℝ) :
      IsQuantitativelySymmetric hv j ε w s ↔
        IsQuantitativelySymmetric hu j ε x (2 * s) := by
    simpa only [hv, hcenter] using
      isQuantitativelySymmetric_compAddSmul_iff hu j ε a w
        (by norm_num : (0 : ℝ) < 2) s
  have hfinev : ∀ z s, 0 < s → s < 1 / (10 : ℝ) ^ 16 → cv z ≤ s →
      ∃ (y : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (v : EuclideanSpace ℝ (Fin d)),
        y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3 ∧
        dist y z < 3 * s / 4 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hv P y ((10 : ℝ) ^ 16 * s) < σ ∧
        v - y ∈ Pᗮ ∧ ‖v - y‖ ≤ ξ * s ∧ L z s = AffineSubspace.mk' v P := by
    intro z s hs hscap hcs
    obtain ⟨y, P, v, hg, hyz, hq, hP, hS, hn, hshift, hL⟩ := hfine z s hs hscap hcs
    let q := if cv z < s then s else min (3 * s / 2) ((s + 1 / (10 : ℝ) ^ 16) / 2)
    have hyz' : dist y z < 3 * s / 4 := by
      change dist y z < q / 2 at hyz
      change q ≤ 3 * s / 2 at hq
      linarith only [hyz, hq]
    exact ⟨y, P, v, reduced_joint_good_mem hg, hyz', hP, hS, hn, hshift, hL⟩
  have hstrict (s : ℝ) (hs : 0 < s) (hs2 : s ≤ 2) (hcs : cv w < s) :
      IsQuantitativelySymmetric hv k β w s :=
    isQuantitativelySymmetric_on_actual_annular_limit_of_normal_shifts
      hvstationary hΩv P₀ hP₀ hξ h4v hglobalv hEv L hF D hsmall hback hfinev
        hwrange hw hs hs2 hcs hplaneBudget
  have hD : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin d))) 3, ball z (1 / (10 : ℝ) ^ 16) ⊆ Ωv := by
    intro z hz
    apply (ball_subset_ball' (y := (0 : (EuclideanSpace ℝ (Fin d)))) ?_).trans h4v
    have hz' : dist z 0 < 3 := hz
    have htau : (1 / (10 : ℝ) ^ 16) ≤ 1 := by norm_num
    linarith only [hz', htau]
  have hballcap : ball w (1 / (10 : ℝ) ^ 16) ⊆ Ωv := by
    apply (ball_subset_ball' (y := (0 : (EuclideanSpace ℝ (Fin d)))) ?_).trans h4v
    have hw' : dist w 0 < 2 := hw
    have htau : (1 / (10 : ℝ) ^ 16) ≤ 1 := by norm_num
    linarith only [hw', htau]
  have hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 (1 / (10 : ℝ) ^ 16)) := by
    cases bounded with
    | false => exact hvstationary.monotoneOn_annularGoodRadius hΩv hΩvb hD k g ε₀ M
    | true =>
      exact hvstationary.monotoneOn_windowedAnnularGoodRadius hΩv hΩvb hD 1 k g ε₀ M
  have htrunc := D.physical_witnessRadiusEnvelope_eq_truncated_on_normalized_limit
    Good P₀ hF hsmall (by norm_num) hmono hback hwrange hw
  have hstop (s : ℝ) (hcs : cv w ≤ s) (hscap : s < 1 / (10 : ℝ) ^ 16) :
      ¬ IsQuantitativelySymmetric hv (k + 1) εmid w s := by
    have hts : truncatedWitnessRadius (1 / 2) (1 / (10 : ℝ) ^ 16) Good w ≤ s :=
      htrunc ▸ hcs
    cases bounded with
    | false =>
      exact hvstationary.not_isQuantitativelySymmetric_of_stoppingRadius_le
        hΩv hΩvb hD hballcap hεmid hgoodBudget hscap hts
    | true =>
      exact hvstationary.not_isQuantitativelySymmetric_of_windowed_stoppingRadius_le
        hΩv hΩvb hD hballcap hεmid hgoodBudget hscap (by norm_num) hts
  have hfall (s : ℝ) (hscap : 1 / (10 : ℝ) ^ 16 ≤ s) (hs2 : s ≤ 2) :
      ¬ IsQuantitativelySymmetric hv (k + 1) ε₁ w s := by
    intro hh
    have hbound := hfallbackBound n u o hu a P₀ k Good L D hF hstationary ha henergy
      hscore hrad houter hsmall hback (by simpa only [div_eq_mul_inv, one_mul] using hnormalBudget)
      x (2 * s) hx hxrange (by linarith only [hscap]) (by linarith only [hs2])
    exact hbound ((hsymmetry (k + 1) ε₁ s).mp hh)
  have hpositive : IsQuantitativelySymmetric hv k δann w rv := by
    by_cases hcr : cv w < rv
    · have hh := hstrict rv hrv hrv2 hcr
      have hβ : 0 < β := hh.tolerance_pos
      have hp : 1 ≤ (200 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hβann : β ≤ δann := by nlinarith only [hp, hβ, hpositiveBudget]
      exact reduced_band_symmetry_tolerance_mono hh hβann
    · have hrc : rv ≤ cv w := le_of_not_gt hcr
      have hc : 0 < cv w := hrv.trans_le hrc
      have hh := hstrict (2 * cv w) (by positivity)
        (by linarith only [hcap]) (by linarith only [hc])
      exact reduced_band_symmetry_tolerance_mono
        (hh.on_reduced_band hrband hrc) hpositiveBudget
  have hnegative : ¬ IsQuantitativelySymmetric hv (k + 1) εann w rv := by
    by_cases hcr : cv w ≤ rv
    · by_cases hrcap : rv < 1 / (10 : ℝ) ^ 16
      · intro hh
        exact hstop rv hcr hrcap (reduced_band_symmetry_tolerance_mono hh ham)
      · intro hh
        exact hfall rv (le_of_not_gt hrcap) hrv2
          (reduced_band_symmetry_tolerance_mono hh (ham.trans (hm0.trans h01)))
    · have hrc : rv < cv w := lt_of_not_ge hcr
      have hc : 0 < cv w := hrv.trans hrc
      have hendpoint : ¬ IsQuantitativelySymmetric hv (k + 1) εmid w (cv w) := by
        by_cases hccap : cv w < 1 / (10 : ℝ) ^ 16
        · exact hstop (cv w) le_rfl hccap
        · intro hh
          exact hfall (cv w) (le_of_not_gt hccap) (by linarith only [hcap])
            (reduced_band_symmetry_tolerance_mono hh (hm0.trans h01))
      have hpos4 := hstrict (4 * cv w) (by positivity)
        (by linarith only [hcap]) (by linarith only [hc])
      have hball1 : ball w 1 ⊆ Ωv := by
        apply (ball_subset_ball' (y := (0 : (EuclideanSpace ℝ (Fin d)))) ?_).trans h4v
        have hw' : dist w 0 < 2 := hw
        linarith only [hw']
      exact hvstationary.not_isQuantitativelySymmetric_on_reduced_band hd hΩv w
        (by linarith only [hcap]) hball1 hEv hpos4 hendpoint htransferBudget hrband hrc.le
  have hrscale : 2 * rv = r := by dsimp only [rv]; ring
  constructor
  · simpa only [hrscale] using (hsymmetry k δann rv).mp hpositive
  · intro hh
    exact hnegative ((hsymmetry (k + 1) εann rv).mpr (by simpa only [hrscale] using hh))


/-- On the SAME fourfold actual limit from the enlarged family, both symmetry
conditions hold at every physical radius above the reduced cutoff and at most4.
The original target tolerance is retained, and the global nonsymmetry gap is
explicit. The scalar plane/transfer budgets remain explicit inputs to the
simultaneous tolerance-selection step; no annular/packing conclusion is asserted.

The whole-window threshold is uniform in target dimension, map, anchor, rank,
energy baseline M and selected data. The selected Good predicate uses epsilon0,
while the stopping endpoint uses epsilonMid and the fallback uses epsilon1. -/
theorem exists_pos_symmetry_on_fourfold_reduced_cutoff
    {d : ℕ} (hd : 0 < d) (Λ : ℝ) {εann : ℝ} (hεann : 0 < εann) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d))
        (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ)
        (M g β δann : ℝ),
      have hv : ∀ j : Fin n, MemW1pWitness 2
        (fun y : EuclideanSpace ℝ (Fin d) => u (a + (2 : ℝ) • y) j)
        ((fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹' ball o 20) :=
          fun j => (hu j).compAddSmul a two_ne_zero
      have cv : EuclideanSpace ℝ (Fin d) → ℝ := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (annularGoodRadius hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun z s => if cv z < s then s
        else min (3 * s / 2) ((s + 1 / (10 : ℝ) ^ 16) / 2)
      ∀ {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
        (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
        (hF : IsReifenbergSubspaceFamily k Δ (fun z => cv ((2 : ℝ) • z) / 2)
          (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
            (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
        (D : Reifenberg.CutoffData (fun z => cv ((2 : ℝ) • z) / 2) M₁ M₂),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P₀ a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      weakSymmetryEnergy hu P₀ a 8 < g →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ z s, 1 / (10 : ℝ) ^ 16 ≤ s → L z s = P₀.toAffineSubspace) →
      (∀ z s, 0 < s → s < 1 / (10 : ℝ) ^ 16 → cv z ≤ s →
        ∃ (y : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          annularGoodRadius hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M y (q z s) ∧
          dist y z < q z s / 2 ∧ q z s ≤ 3 * s / 2 ∧
          Module.finrank ℝ P = k ∧
          weakSymmetryEnergy hv P y ((10 : ℝ) ^ 16 * s) < g ∧
          L z s = AffineSubspace.mk' y P) →
      4 * ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) /
        (10 : ℝ) ^ 16 ≤ η →
      g ≤ εmid / 4 →
      3 * (4 * (10 : ℝ) ^ 16) ^ d * g +
        2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
            ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) < β →
      (200 : ℝ) ^ d * β ≤ δann →
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) * (100 : ℝ) ^ d *
        Real.sqrt (((2 : ℝ) ^ (2 - (d : ℝ)) * Λ) /
          (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) * Real.sqrt (2 * β) ≤ εann →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), ‖x - a‖ < 4 →
        (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) →
        (2 * cv ((1 / 2 : ℝ) • (x - a))) / 100 < r → r ≤ 4 →
        IsQuantitativelySymmetric hu k δann x r ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) εann x r := by
  obtain ⟨η, hη, happly⟩ := reduced_joint_symmetry_engine false hd Λ hεann
  refine ⟨η, hη, ?_⟩
  intro n u o hu a P₀ k M g β δann
  dsimp only
  intro M₁ M₂ Δ L hF D hstationary ha hP₀ henergy hscore hrad h8 houter
    hsmall hback hfine hnormalBudget hgoodBudget hplaneBudget hpositiveBudget htransferBudget
  exact happly n u o hu a P₀ k M g g 0 β δann L hF D (by norm_num) le_rfl
    hstationary ha hP₀ henergy hscore hrad h8 houter hsmall hback
    (fun z s hs hscap hcs => by
      obtain ⟨y, P, hg, hyz, hq, hP, hS, hL⟩ := hfine z s hs hscap hcs
      exact ⟨y, P, y, hg, hyz, hq, hP, hS, by simp, by simp, hL⟩)
    hnormalBudget hgoodBudget (by simpa only [add_zero] using hplaneBudget)
    hpositiveBudget htransferBudget

/-- The same actual bounded-window family satisfies both symmetry conclusions
through physical radius4. No all-source Good certificate is inferred. -/
theorem exists_pos_symmetry_on_fourfold_windowed_reduced_cutoff
    {d : ℕ} (hd : 0 < d) (Λ : ℝ) {εann : ℝ} (hεann : 0 < εann) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d))
        (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ)
        (M g β δann : ℝ),
      have hv : ∀ j : Fin n, MemW1pWitness 2
        (fun y : EuclideanSpace ℝ (Fin d) => u (a + (2 : ℝ) • y) j)
        ((fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹' ball o 20) :=
          fun j => (hu j).compAddSmul a two_ne_zero
      have cv : EuclideanSpace ℝ (Fin d) → ℝ := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun z s => if cv z < s then s
        else min (3 * s / 2) ((s + 1 / (10 : ℝ) ^ 16) / 2)
      ∀ {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
        (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
        (hF : IsReifenbergSubspaceFamily k Δ (fun z => cv ((2 : ℝ) • z) / 2)
          (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
            (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
        (D : Reifenberg.CutoffData (fun z => cv ((2 : ℝ) • z) / 2) M₁ M₂),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P₀ a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      weakSymmetryEnergy hu P₀ a 8 < g →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ z s, 1 / (10 : ℝ) ^ 16 ≤ s → L z s = P₀.toAffineSubspace) →
      (∀ z s, 0 < s → s < 1 / (10 : ℝ) ^ 16 → cv z ≤ s →
        ∃ (y : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          windowedAnnularGoodRadius hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
            k g ε₀ M y (q z s) ∧
          dist y z < q z s / 2 ∧ q z s ≤ 3 * s / 2 ∧
          Module.finrank ℝ P = k ∧
          weakSymmetryEnergy hv P y ((10 : ℝ) ^ 16 * s) < g ∧
          L z s = AffineSubspace.mk' y P) →
      4 * ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) /
        (10 : ℝ) ^ 16 ≤ η →
      g ≤ εmid / 4 →
      3 * (4 * (10 : ℝ) ^ 16) ^ d * g +
        2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
            ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) < β →
      (200 : ℝ) ^ d * β ≤ δann →
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) * (100 : ℝ) ^ d *
        Real.sqrt (((2 : ℝ) ^ (2 - (d : ℝ)) * Λ) /
          (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) * Real.sqrt (2 * β) ≤ εann →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), ‖x - a‖ < 4 →
        (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) →
        (2 * cv ((1 / 2 : ℝ) • (x - a))) / 100 < r → r ≤ 4 →
        IsQuantitativelySymmetric hu k δann x r ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) εann x r := by
  obtain ⟨η, hη, happly⟩ := reduced_joint_symmetry_engine true hd Λ hεann
  refine ⟨η, hη, ?_⟩
  intro n u o hu a P₀ k M g β δann
  dsimp only
  intro M₁ M₂ Δ L hF D hstationary ha hP₀ henergy hscore hrad h8 houter
    hsmall hback hfine hnormalBudget hgoodBudget hplaneBudget hpositiveBudget htransferBudget
  exact happly n u o hu a P₀ k M g g 0 β δann L hF D (by norm_num) le_rfl
    hstationary ha hP₀ henergy hscore hrad h8 houter hsmall hback
    (fun z s hs hscap hcs => by
      obtain ⟨y, P, hg, hyz, hq, hP, hS, hL⟩ := hfine z s hs hscap hcs
      exact ⟨y, P, y, hg, hyz, hq, hP, hS, by simp, by simp, hL⟩)
    hnormalBudget hgoodBudget (by simpa only [add_zero] using hplaneBudget)
    hpositiveBudget htransferBudget

/-- A bounded-window actual limit has reduced-cutoff symmetry with independent
Good tolerance, selected score and retained normal displacement. The same
actual envelope, family and D are used in the positive and negative conclusions.
This is the normal-shift sibling; the two raw public types are unchanged. -/
theorem exists_pos_symmetry_on_fourfold_windowed_reduced_cutoff_of_normal_shifts
    {d : ℕ} (hd : 0 < d) (Λ : ℝ) {εann : ℝ} (hεann : 0 < εann) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d))
        (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ)
        (M g σ ξ β δann : ℝ),
      have hv : ∀ j : Fin n, MemW1pWitness 2
        (fun y : EuclideanSpace ℝ (Fin d) => u (a + (2 : ℝ) • y) j)
        ((fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹' ball o 20) :=
          fun j => (hu j).compAddSmul a two_ne_zero
      have cv : EuclideanSpace ℝ (Fin d) → ℝ := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun z s => if cv z < s then s
        else min (3 * s / 2) ((s + 1 / (10 : ℝ) ^ 16) / 2)
      ∀ {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
        (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
        (hF : IsReifenbergSubspaceFamily k Δ (fun z => cv ((2 : ℝ) • z) / 2)
          (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
            (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
        (D : Reifenberg.CutoffData (fun z => cv ((2 : ℝ) • z) / 2) M₁ M₂),
      0 ≤ ξ → g ≤ σ → IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P₀ a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      weakSymmetryEnergy hu P₀ a 8 < g →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ z s, 1 / (10 : ℝ) ^ 16 ≤ s → L z s = P₀.toAffineSubspace) →
      (∀ z s, 0 < s → s < 1 / (10 : ℝ) ^ 16 → cv z ≤ s →
        ∃ (y : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
          (v : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
            k g ε₀ M y (q z s) ∧
          dist y z < q z s / 2 ∧ q z s ≤ 3 * s / 2 ∧
          Module.finrank ℝ P = k ∧
          weakSymmetryEnergy hv P y ((10 : ℝ) ^ 16 * s) < σ ∧
          v - y ∈ Pᗮ ∧ ‖v - y‖ ≤ ξ * s ∧ L z s = AffineSubspace.mk' v P) →
      4 * ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) /
        (10 : ℝ) ^ 16 ≤ η →
      g ≤ εmid / 4 →
      3 * (4 * (10 : ℝ) ^ 16) ^ d * σ +
        2 * ((((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
            ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) < β →
      (200 : ℝ) ^ d * β ≤ δann →
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) * (100 : ℝ) ^ d *
        Real.sqrt (((2 : ℝ) ^ (2 - (d : ℝ)) * Λ) /
          (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) * Real.sqrt (2 * β) ≤ εann →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), ‖x - a‖ < 4 →
        (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) →
        (2 * cv ((1 / 2 : ℝ) • (x - a))) / 100 < r → r ≤ 4 →
        IsQuantitativelySymmetric hu k δann x r ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) εann x r := by
  exact reduced_joint_symmetry_engine true hd Λ hεann

end DeGiorgi
end
