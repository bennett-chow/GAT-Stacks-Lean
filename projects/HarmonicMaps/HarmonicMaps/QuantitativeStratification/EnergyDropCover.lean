/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Normed.FiniteCenterPacking
import HarmonicMaps.Analysis.Sobolev.MovingSpatialEnergy
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Geometry.AffineTubePacking
import HarmonicMaps.QuantitativeStratification.ConeSplitting
import HarmonicMaps.QuantitativeStratification.HighEnergyLocalization
import HarmonicMaps.QuantitativeStratification.SymmetryScale
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.Topology.MetricSpace.SeparatedCover

/-!
# Whole-cell energy-drop covers with the original baseline

For actual stationary Sobolev data, radial center comparison first controls an
enlarged high-energy locus. Cone splitting puts that locus near a lower-rank
plane. A finite separated cover is classified by whole-cell energy suprema;
the actual exceptional centers then satisfy the geometric small-content bound.
All energies and the radius-16 baseline use the original source witnesses.

The geometry precedes the analytic tolerances. The radial tolerance depends on
the requested inner symmetry tolerance. Marker packing retains its enclosing
radius factor; no enlarged-child intersection packing or full First Scale
construction is asserted.

Source: Chow--Jiang--Naber, Chapter9 `p:annular_decomp:symmetry_energy`,
received-2026-10-23; corrected working proofs in complete v62 and v63,
including `l:annular_decomp:shifted_anchor_cover`. A near-maximal shifted
anchor supplies the large-radius radial input without changing the source,
covered ball or baseline. Both source-window variants share one private
analytic localization and tolerance argument.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace DeGiorgi

variable {d n : ℕ}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private def commonLocalizationRadialGapConstant (d : ℕ) (r q : ℝ) : ℝ :=
  (d : ℝ) / (4 * (r ^ (-(d : ℝ)) - q ^ (-(d : ℝ))) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r))

private theorem commonLocalizationRadialGapConstant_pos (hd : 0 < d)
    {r q : ℝ} (hr : 0 < r) (hrq : r < q) :
    0 < commonLocalizationRadialGapConstant d r q := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : q ^ (-(d : ℝ)) < r ^ (-(d : ℝ)) :=
    Real.rpow_lt_rpow_of_neg hr hrq (neg_neg_of_pos hd')
  have hV : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne'
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  exact div_pos hd' (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) hV)

private theorem common_localization_affine_preimage_bounded
    (a : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Bornology.IsBounded
      ((fun z : EuclideanSpace ℝ (Fin d) => a + (4 : ℝ) • z) ⁻¹' ball a R) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) => a + (4 : ℝ) • z) ⁻¹'
      ball a R = ball (0 : EuclideanSpace ℝ (Fin d)) (R / 4) := by
    simpa only [smul_zero, add_zero, show (4 : ℝ) * (R / 4) = R by ring] using
      Metric.preimage_add_smul_ball a (0 : EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < 4) (R / 4)
  rw [heq]
  exact isBounded_ball

/-- Scalar-budget version of the enlarged-center analytic localization.
The original central upper baseline is an actual premise, and the upper bound
at other centers is derived from stationarity and the actual radial score. -/
private theorem common_high_energy_localization
    {R q r A : ℝ} (hr : 0 < r) (hrq : r < q) (hA : 0 < A)
    (hmargin : A + q < R) (hcone : 1 + A / 4 ≤ r / 4)
    (a : EuclideanSpace ℝ (Fin d))
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a R)}
    (h : IsDomainStationary hu) (hd : 0 < d)
    {k : ℕ} {τ Λ M δ ε ξ t : ℝ}
    (hτ : 0 < τ)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (henergy : (∫ y in ball a R, weakEnergyDensity hu y) ≤ Λ)
    (hcentral : regularizedDirichletEnergy hu a q ≤ M)
    (hbase : IsQuantitativelySymmetric hu 0 δ a R)
    (hrestrict : (R / r) ^ d * δ ≤ ε)
    (hpinch : commonLocalizationRadialGapConstant d r q * (2 * ξ) ≤ ε)
    (hbudget :
      2 * q ^ (1 - (d : ℝ)) * Λ * t * A +
        4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) * Real.sqrt Λ *
          Real.sqrt (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) R) * δ) ≤ ξ)
    (hnot : ¬ IsQuantitativelySymmetric hu k
      (coneSplittingConstant d (τ / 4) (A / 4) (r / 4) * ε) a 4) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
      ∀ y ∈ ball a A, M - ξ < regularizedDirichletEnergy hu y r →
        infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ := by
  classical
  have hq : 0 < q := hr.trans hrq
  have hR : 0 < R := by linarith only [hq, hA, hmargin]
  have hrR : r < R := by linarith only [hrq, hA, hmargin]
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) R)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 hR).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  have hI : (∫ y in ball a R, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤ V * δ := by
    have hs := ((isQuantitativelySymmetric_zero_iff hu δ a R).mp hbase).2.2.le
    rw [setAverage_eq, Measure.addHaar_real_ball_center] at hs
    have hh := mul_le_mul_of_nonneg_left hs hV.le
    simpa only [smul_eq_mul, V, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] using hh
  have hupper (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ ball a A) :
      regularizedDirichletEnergy hu y q ≤ M + ξ := by
    have hh := h.regularizedDirichletEnergy_le_center_add_radial_error
      (A := A) (q := q) (z := y) hy.le hq hmargin ht ht1
    apply hh.trans
    calc
      _ ≤ M + (2 * q ^ (1 - (d : ℝ)) * Λ * t * A +
          4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) * Real.sqrt Λ *
            Real.sqrt (V * δ)) := by
        rw [add_assoc]
        gcongr
      _ ≤ M + ξ := add_le_add le_rfl hbudget
  have hball (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ ball a A) :
      ball y q ⊆ ball a R := by
    apply ball_subset_ball'
    have hh : dist y a < A := hy
    linarith only [hh, hmargin]
  have hbaser : IsQuantitativelySymmetric hu 0 ε a r := by
    obtain ⟨_, hb, P, hP, hscore⟩ := hbase
    refine ⟨hr, (ball_subset_ball hrR.le).trans hb, P, hP, ?_⟩
    have hh := weakSymmetryEnergy_le_scale_ratio hu P a
      hr hrR.le hb
    exact (hh.trans_lt (mul_lt_mul_of_pos_left hscore
      (pow_pos (div_pos hR hr) d))).trans_le hrestrict
  let S := {y ∈ ball a A | M - ξ < regularizedDirichletEnergy hu y r}
  have hcentersr (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ S) :
      IsQuantitativelySymmetric hu 0 ε y r := by
    have hdrop : regularizedDirichletEnergy hu y q -
        regularizedDirichletEnergy hu y r < 2 * ξ := by
      linarith only [hupper y hy.1, hy.2]
    have hh := h.radial_average_le_regularizedDirichletEnergy_sub hd
      measurableSet_ball isBounded_ball y hr hrq (hball y hy.1)
    rw [Measure.addHaar_real_ball_center] at hh
    change (⨍ z in ball y r, ‖weakDifferential hu z (z - y)‖ ^ 2) ≤
      commonLocalizationRadialGapConstant d r q * (regularizedDirichletEnergy hu y q -
        regularizedDirichletEnergy hu y r) at hh
    rw [isQuantitativelySymmetric_zero_iff]
    exact ⟨hr, (ball_subset_ball hrq.le).trans (hball y hy.1),
      hh.trans_lt ((mul_lt_mul_of_pos_left hdrop
        (commonLocalizationRadialGapConstant_pos hd hr hrq)).trans_le hpinch)⟩
  let F := fun z : EuclideanSpace ℝ (Fin d) => a + (4 : ℝ) • z
  let T := fun y : EuclideanSpace ℝ (Fin d) => (4 : ℝ)⁻¹ • (y - a)
  let hv (j : Fin n) := (hu j).compAddSmul a (by norm_num : (4 : ℝ) ≠ 0)
  have hFT (y : EuclideanSpace ℝ (Fin d)) : F (T y) = y := by
    simp only [F, T, smul_smul, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
      one_smul, add_sub_cancel]
  have hbasev : IsQuantitativelySymmetric hv 0 ε 0 (r / 4) := by
    apply (isQuantitativelySymmetric_compAddSmul_iff hu 0 ε a 0
      (by norm_num : (0 : ℝ) < 4) (r / 4)).mpr
    simpa only [smul_zero, add_zero, show (4 : ℝ) * (r / 4) = r by ring] using hbaser
  have hcentersv (z) (hz : z ∈ T '' S) : IsQuantitativelySymmetric hv 0 ε z (r / 4) := by
    obtain ⟨y, hy, rfl⟩ := hz
    apply (isQuantitativelySymmetric_compAddSmul_iff hu 0 ε a (T y)
      (by norm_num : (0 : ℝ) < 4) (r / 4)).mpr
    change IsQuantitativelySymmetric hu 0 ε (F (T y)) (4 * (r / 4))
    rw [hFT, show (4 : ℝ) * (r / 4) = r by ring]
    exact hcentersr y hy
  have hnorm (z) (hz : z ∈ T '' S) : ‖z - 0‖ ≤ A / 4 := by
    obtain ⟨y, hy, rfl⟩ := hz
    have hh : ‖y - a‖ < A := hy.1
    simp only [T, sub_zero, norm_smul, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
    nlinarith only [hh.le]
  have hnotv : ¬ IsQuantitativelySymmetric hv k
      (coneSplittingConstant d (τ / 4) (A / 4) (r / 4) * ε) 0 1 := by
    intro hh
    apply hnot
    have ht := (isQuantitativelySymmetric_compAddSmul_iff hu k _ a 0
      (by norm_num : (0 : ℝ) < 4) 1).mp hh
    simpa using ht
  obtain ⟨L, hL, hnear⟩ := exists_low_rank_tube_of_radial_symmetry_centers hv
    (common_localization_affine_preimage_bounded a R) 0 (T '' S)
    (by positivity : 0 < τ / 4) (by positivity : 0 ≤ A / 4) hcone
    hnorm hbasev hcentersv hnotv
  refine ⟨L, hL, ?_⟩
  intro y hy he
  have hh := hnear (T y) ⟨y, ⟨hy, he⟩, rfl⟩
  have hdist (z : EuclideanSpace ℝ (Fin d)) :
      infDist z (L : Set (EuclideanSpace ℝ (Fin d))) = ‖Lᗮ.starProjection z‖ := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Lᗮ.norm_starProjection_eq_infDist z).symm
  rw [sub_zero, hdist] at hh
  dsimp only [T] at hh
  rw [map_smul, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)] at hh
  rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal]
  nlinarith only [hh]

/-- Uniform positive analytic budgets, fixed before target dimension, actual map,
rank, center, and baseline. The outer radial tolerance depends on the requested
inner symmetry tolerance. -/
private theorem exists_common_localization_tolerances (d : ℕ) (hd : 0 < d)
    {R q r A : ℝ} (hr : 0 < r) (hrq : r < q) (hA : 0 < A)
    (hmargin : A + q < R) (hcone : 1 + A / 4 ≤ r / 4)
    {Λ τ β : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 < τ) (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} (a : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a R)),
        IsDomainStationary hu →
        (∫ y in ball a R, weakEnergyDensity hu y) ≤ Λ →
        ∀ {k : ℕ} {M : ℝ}, regularizedDirichletEnergy hu a q ≤ M →
        IsQuantitativelySymmetric hu 0 δ a R →
        ¬ IsQuantitativelySymmetric hu k β a 4 →
        ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
          ∀ y ∈ ball a A,
            M - ξ < regularizedDirichletEnergy hu y r →
            infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ := by
  have hq : 0 < q := hr.trans hrq
  have hR : 0 < R := by linarith only [hq, hA, hmargin]
  let C := coneSplittingConstant d (τ / 4) (A / 4) (r / 4)
  have hC : 0 < C := coneSplittingConstant_pos d (τ / 4) (A / 4) (by positivity)
  let ε := β / C
  have hε : 0 < ε := div_pos hβ hC
  let G := commonLocalizationRadialGapConstant d r q
  have hG : 0 < G := commonLocalizationRadialGapConstant_pos hd hr hrq
  let ξ := ε / (4 * G)
  have hξ : 0 < ξ := div_pos hε (mul_pos (by norm_num) hG)
  let Q := q ^ (1 - (d : ℝ))
  have hQ : 0 < Q := Real.rpow_pos_of_pos hq _
  let K := Q * (Λ + 1) * A + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let t := min (1 : ℝ) (ξ / (8 * K))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hξ (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htK : t * (8 * K) ≤ ξ :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * K)).mp (min_le_right _ _)
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) R)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 hR).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  let D := 4 * Q * t ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt V
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let δ := min (ε / (2 * (R / r) ^ d)) ((ξ / (4 * (D + 1))) ^ 2)
  have hδ : 0 < δ := lt_min (by positivity) (sq_pos_of_pos (by positivity))
  have hrestrict : (R / r) ^ d * δ ≤ ε := by
    have hh := mul_le_mul_of_nonneg_left (min_le_left (ε / (2 * (R / r) ^ d))
      ((ξ / (4 * (D + 1))) ^ 2))
      (pow_nonneg (div_pos hR hr).le d)
    have he : (R / r) ^ d * (ε / (2 * (R / r) ^ d)) = ε / 2 := by
      field_simp [(pow_pos (div_pos hR hr) d).ne']
    change (R / r) ^ d * δ ≤ _ at hh
    exact hh.trans (by rw [he]; linarith only [hε])
  have hpinch : commonLocalizationRadialGapConstant d r q * (2 * ξ) ≤ ε := by
    have he : G * (2 * ξ) = ε / 2 := by
      dsimp only [ξ]
      field_simp [hG.ne']
      norm_num
    change G * (2 * ξ) ≤ ε
    rw [he]
    linarith only [hε]
  have hfirst : 2 * Q * Λ * t * A ≤ ξ / 4 := by
    have hQA : 0 ≤ Q * A := mul_nonneg hQ.le hA.le
    have hc : 2 * Q * Λ * A ≤ 2 * K := by
      dsimp only [K]
      nlinarith only [hQA]
    calc
      _ = (2 * Q * Λ * A) * t := by ring
      _ ≤ (2 * K) * t := mul_le_mul_of_nonneg_right hc ht.le
      _ ≤ ξ / 4 := by nlinarith only [htK]
  have hsqrt : Real.sqrt δ ≤ ξ / (4 * (D + 1)) :=
    (Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ ξ / (4 * (D + 1)))).mpr
      (min_le_right _ _)
  have hsecond : 4 * Q * t ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt (V * δ) ≤
      ξ / 4 := by
    rw [Real.sqrt_mul hV.le]
    calc
      _ = D * Real.sqrt δ := by dsimp only [D]; ring
      _ ≤ D * (ξ / (4 * (D + 1))) := mul_le_mul_of_nonneg_left hsqrt hD
      _ ≤ (D + 1) * (ξ / (4 * (D + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ξ / 4 := by field_simp [(show 0 < D + 1 by positivity).ne']
  have hbudget : 2 * Q * Λ * t * A +
      4 * Q * t ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt (V * δ) ≤ ξ := by
    linarith only [hfirst, hsecond, hξ]
  refine ⟨δ, hδ, ξ, hξ, ?_⟩
  intro n a u hu h henergy k M hcentral hbase hnot
  apply common_high_energy_localization hr hrq hA hmargin hcone a h hd hτ ht ht1
    henergy hcentral hbase hrestrict hpinch hbudget
  have he : coneSplittingConstant d (τ / 4) (A / 4) (r / 4) * ε = β := by
    change C * (β / C) = β
    field_simp [hC.ne']
  simpa only [he] using hnot


/-- Centered source-window specialization of the shared analytic engine. -/
private theorem exists_enlarged_localization_tolerances (d : ℕ) (hd : 0 < d)
    {Λ τ β : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 < τ) (hτ10 : τ ≤ 1 / 10) (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} (a : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a 10)),
        IsDomainStationary hu →
        (∫ y in ball a 10, weakEnergyDensity hu y) ≤ Λ →
        ∀ {k : ℕ} {M : ℝ}, regularizedDirichletEnergy hu a 8 ≤ M →
        IsQuantitativelySymmetric hu 0 δ a 10 →
        ¬ IsQuantitativelySymmetric hu k β a 4 →
        ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
          ∀ y ∈ ball a (1 + 2 * τ),
            M - ξ < regularizedDirichletEnergy hu y 6 →
            infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ := by
  exact exists_common_localization_tolerances d hd
    (R := 10) (q := 8) (r := 6) (A := 1 + 2 * τ)
    (by norm_num) (by norm_num) (by positivity)
    (by linarith only [hτ10]) (by linarith only [hτ10]) hΛ hτ hβ

/-- Shifted-anchor source-window specialization of the shared analytic engine. -/
private theorem exists_shifted_localization_tolerances (d : ℕ) (hd : 0 < d)
    {Λ τ β : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 < τ) (hτ10 : τ ≤ 1 / 10) (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} (a : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a 15)),
        IsDomainStationary hu →
        (∫ y in ball a 15, weakEnergyDensity hu y) ≤ Λ →
        ∀ {k : ℕ} {M : ℝ}, regularizedDirichletEnergy hu a 12 ≤ M →
        IsQuantitativelySymmetric hu 0 δ a 15 →
        ¬ IsQuantitativelySymmetric hu k β a 4 →
        ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
          ∀ y ∈ ball a (2 + 2 * τ),
            M - ξ < regularizedDirichletEnergy hu y 8 →
            infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ := by
  exact exists_common_localization_tolerances d hd
    (R := 15) (q := 12) (r := 8) (A := 2 + 2 * τ)
    (by norm_num) (by norm_num) (by positivity)
    (by linarith only [hτ10]) (by linarith only [hτ10]) hΛ hτ hβ

/-- A finite fixed-radius cover classified using whole cells. Every cell has
either the strict original-baseline energy drop or a center near the actual
lower-rank plane. The scalar output gap is `ξ/2`. -/
private theorem finite_whole_ball_energy_drop_or_near_plane
    (a : EuclideanSpace ℝ (Fin d))
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a 10)}
    (h : IsDomainStationary hu)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {τ M ξ : ℝ} (hτ : 0 < τ) (hτ10 : τ ≤ 1 / 10) (hξ : 0 < ξ)
    (hnear : ∀ y ∈ ball a (1 + 2 * τ),
      M - ξ < regularizedDirichletEnergy hu y 6 →
        infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ) :
    ∃ J : Finset (EuclideanSpace ℝ (Fin d)),
      (J : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball a 1 ∧
      Metric.IsSeparated (ENNReal.ofReal τ) (J : Set (EuclideanSpace ℝ (Fin d))) ∧
      ball a 1 ⊆ ⋃ z ∈ J, ball z (2 * τ) ∧
      ∀ z ∈ J, ball z (40 * τ) ⊆ ball a 10 ∧
        ((sSup ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
          ball z (2 * τ)) < M - ξ / 2) ∨
          infDist z (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < 3 * τ) := by
  classical
  obtain ⟨C, hCa, hC, hsep, hcover⟩ :=
    Metric.exists_finite_separated_cover_of_totallyBounded
      (ε := Real.toNNReal τ) (Real.toNNReal_pos.mpr hτ)
      ((isCompact_closedBall a 1).totallyBounded.subset ball_subset_closedBall)
  refine ⟨hC.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hCa
  · simpa only [Set.Finite.coe_toFinset, ENNReal.ofReal] using hsep
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := hcover hy
    have hdist : dist y z ≤ τ := by
      change edist y z ≤ (ENNReal.ofReal τ) at hyz
      exact (edist_le_ofReal hτ.le).mp hyz
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hC.mem_toFinset.mpr hz,
      hdist.trans_lt (by linarith only [hτ])⟩⟩
  · intro z hz
    have hza : dist z a < 1 := hCa (hC.mem_toFinset.mp hz)
    refine ⟨?_, ?_⟩
    · apply ball_subset_ball'
      linarith only [hza, hτ10]
    · have hinner (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ ball z (2 * τ)) :
          y ∈ ball a (1 + 2 * τ) := by
        have hyz : dist y z < 2 * τ := hy
        exact (dist_triangle y z a).trans_lt (by linarith only [hyz, hza])
      by_cases hhigh : ∃ y ∈ ball z (2 * τ),
          M - ξ < regularizedDirichletEnergy hu y 6
      · right
        obtain ⟨y, hy, he⟩ := hhigh
        have hn := hnear y (hinner y hy) he
        have hyz : dist z y < 2 * τ := by simpa only [mem_ball, dist_comm] using hy
        exact (infDist_le_infDist_add_dist (x := z) (y := y)).trans_lt
          (by linarith only [hn, hyz])
      · left
        have hgap (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ ball z (2 * τ)) :
            regularizedDirichletEnergy hu y (32 * τ) ≤ M - ξ := by
          have h6 : regularizedDirichletEnergy hu y 6 ≤ M - ξ :=
            le_of_not_gt (fun he => hhigh ⟨y, hy, he⟩)
          have hball6 : ball y 6 ⊆ ball a 10 := by
            apply ball_subset_ball'
            have hh : dist y a < 1 + 2 * τ := hinner y hy
            linarith only [hh, hτ10]
          have hr6 : 32 * τ ≤ 6 := by linarith only [hτ10]
          exact (h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball
            y hball6 ⟨by positivity, hr6⟩ ⟨by norm_num, le_rfl⟩ hr6).trans h6
        have hne : ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
            ball z (2 * τ)).Nonempty :=
          (Metric.nonempty_ball.mpr (by positivity : 0 < 2 * τ)).image _
        have hs : sSup ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
            ball z (2 * τ)) ≤ M - ξ := by
          apply csSup_le hne
          rintro _ ⟨y, hy, rfl⟩
          exact hgap y hy
        exact hs.trans_lt (by linarith only [hξ])

/-- Original unit-scale baseline specialization. All energies in the output use
the original witness on `B20(o)`. The baseline is its actual radius-16 supremum
over `B1(o)`, and no center-membership or source-containment premise is omitted.

This produces the finite whole-cell classification only. The separate small
exceptional-content and marker-packing arguments are not conclusions here. -/
theorem exists_original_baseline_whole_ball_cover_tolerances (d : ℕ) (hd : 0 < d)
    {Λ τ β : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 < τ) (hτ10 : τ ≤ 1 / 10) (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
        IsDomainStationary hu →
        (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
        ∀ {k : ℕ}, IsQuantitativelySymmetric hu 0 δ o 10 →
        ¬ IsQuantitativelySymmetric hu k β o 4 →
        let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
        ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
          (∀ y ∈ ball o (1 + 2 * τ), M - ξ < regularizedDirichletEnergy hu y 6 →
            infDist y (AffineSubspace.mk' o L : Set (EuclideanSpace ℝ (Fin d))) < τ) ∧
          ∃ J : Finset (EuclideanSpace ℝ (Fin d)),
            (J : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            Metric.IsSeparated (ENNReal.ofReal τ)
              (J : Set (EuclideanSpace ℝ (Fin d))) ∧
            ball o 1 ⊆ ⋃ z ∈ J, ball z (2 * τ) ∧
            ∀ z ∈ J, ball z (40 * τ) ⊆ ball o 20 ∧
              ((sSup ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
                ball z (2 * τ)) < M - ξ / 2) ∨
                infDist z (AffineSubspace.mk' o L : Set (EuclideanSpace ℝ (Fin d))) < 3 * τ) := by
  obtain ⟨δ, hδ, ξ, hξ, hloc⟩ := exists_enlarged_localization_tolerances d hd hΛ hτ hτ10 hβ
  refine ⟨δ, hδ, ξ, hξ, ?_⟩
  intro n o u hu h henergy k hbase hnot
  dsimp only
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  have hb : BddAbove ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) := by
    refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ * Λ, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    have he := (norm_regularizedDirichletEnergy_le hu y 16).trans
      (mul_le_mul_of_nonneg_left henergy (norm_nonneg _))
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using he)
  have h16 : regularizedDirichletEnergy hu o 16 ≤ M :=
    le_csSup hb ⟨o, by simp, rfl⟩
  have h10 : ball o 10 ⊆ ball o 20 := ball_subset_ball (by norm_num)
  let hv (j : Fin n) := (hu j).restrict isOpen_ball h10
  have hstat : IsDomainStationary hv := h.restrict measurableSet_ball isOpen_ball h10
  have henergyv : (∫ y in ball o 10, weakEnergyDensity hv y) ≤ Λ := by
    simp only [hv, weakEnergyDensity_restrict]
    exact (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Filter.Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Filter.Eventually.of_forall h10)).trans henergy
  have heq (y : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
      (hquery : ball y r ⊆ ball o 10) :
      regularizedDirichletEnergy hv y r = regularizedDirichletEnergy hu y r :=
    regularizedDirichletEnergy_restrict measurableSet_ball isOpen_ball h10 hu y hr hquery
  have hcentral : regularizedDirichletEnergy hv o 8 ≤ M := by
    rw [heq o (by norm_num) (ball_subset_ball (by norm_num))]
    exact (h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball o
      (ball_subset_ball (by norm_num : (16 : ℝ) ≤ 20))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (8 : ℝ) ≤ 16)).trans h16
  have hbasev : IsQuantitativelySymmetric hv 0 δ o 10 := by
    obtain ⟨hr, _, P, hP, hs⟩ := hbase
    refine ⟨hr, Subset.rfl, P, hP, ?_⟩
    simpa only [hv, weakSymmetryEnergy_restrict] using hs
  have hnotv : ¬ IsQuantitativelySymmetric hv k β o 4 := by
    rintro ⟨hr, hq, P, hP, hs⟩
    apply hnot
    refine ⟨hr, hq.trans h10, P, hP, ?_⟩
    simpa only [hv, weakSymmetryEnergy_restrict] using hs
  obtain ⟨L, hL, hnear⟩ := hloc o hv hstat henergyv hcentral hbasev hnotv
  obtain ⟨J, hJa, hJsep, hJcover, hJgap⟩ :=
    finite_whole_ball_energy_drop_or_near_plane o hstat L hτ hτ10 hξ hnear
  refine ⟨L, hL, ?_, J, hJa, hJsep, hJcover, ?_⟩
  · intro y hy he
    apply hnear y hy
    rw [heq y (by norm_num)]
    · exact he
    · apply ball_subset_ball'
      have hh : dist y o < 1 + 2 * τ := hy
      linarith only [hh, hτ10]
  · intro z hz
    obtain ⟨hsource, hgap⟩ := hJgap z hz
    refine ⟨hsource.trans h10, ?_⟩
    rcases hgap with hgap | hclose
    · left
      have hquery (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ ball z (2 * τ)) :
          ball y (32 * τ) ⊆ ball o 10 := by
        apply Subset.trans _ hsource
        apply ball_subset_ball'
        have hh : dist y z < 2 * τ := hy
        linarith only [hh, hτ]
      have himage : ((fun y => regularizedDirichletEnergy hv y (32 * τ)) ''
          ball z (2 * τ)) = ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
          ball z (2 * τ)) := by
        ext q
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, (heq y (by positivity) (hquery y hy)).symm⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, heq y (by positivity) (hquery y hy)⟩
      rwa [himage] at hgap
    · exact Or.inr hclose

end DeGiorgi

end

open Set Metric MeasureTheory Module
open scoped ENNReal NNReal
noncomputable section

namespace DeGiorgi

/-- Original-baseline whole-cell energy-drop cover and actual exceptional
content. The geometry is fixed before the map and its analytic tolerances.
The marker bound retains the actual ambient radius factor `R^k`.
This does not assert enlarged-child intersection packing. -/
theorem exists_original_baseline_energy_drop_content_cover
    (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧ ∃ C > (0 : ℝ),
      ∀ {Λ β : ℝ}, 0 ≤ Λ → 0 < β →
        ∃ δ > (0 : ℝ), ∃ ξ > (0 : ℝ),
          ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
            {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
            (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
            IsDomainStationary hu →
            (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
            ∀ {k : ℕ}, IsQuantitativelySymmetric hu 0 δ o 10 →
            ¬ IsQuantitativelySymmetric hu k β o 4 →
            let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
            ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
              Disjoint E F ∧
              (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
              ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
              (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
              (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
                ball z r) < M - ξ) ∧
              (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < η ∧
              ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
                {R : ℝ}, 0 ≤ R →
                Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
                (∀ i, (ball (x i) (s i / 2) ∩
                  (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
                (∀ i, ball (x i) (s i) ⊆ ball o R) →
                ∑' i, ENNReal.ofReal (s i) ^ k ≤ ENNReal.ofReal C * ENNReal.ofReal R ^ k := by
  classical
  let τ : ℝ := min (1 / 64) (η / (4 * ((98 : ℝ) ^ d + 1)))
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hτ64 : τ ≤ 1 / 64 := min_le_left _ _
  have hτ10 : τ ≤ 1 / 10 := by linarith only [hτ64]
  have hτhalf : τ ≤ 1 / 2 := by linarith only [hτ10]
  let C : ℝ := (1 + 2 / τ) ^ d
  have hC : 0 < C := by dsimp only [C]; positivity
  have hsmall : 2 * (98 : ℝ) ^ d * τ < η := by
    have hh : τ * (4 * ((98 : ℝ) ^ d + 1)) ≤ η :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hp : 0 < (98 : ℝ) ^ d := by positivity
    nlinarith only [hh, hp, hτ]
  refine ⟨2 * τ, by positivity, by linarith only [hτ64], C, hC, ?_⟩
  intro Λ β hΛ hβ
  obtain ⟨δ, hδ, ξ, hξ, hcover⟩ :=
    exists_original_baseline_whole_ball_cover_tolerances d hd hΛ hτ hτ10 hβ
  refine ⟨δ, hδ, ξ / 2, by positivity, ?_⟩
  intro n o u hu hstat henergy k hbase hnot
  dsimp only
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  obtain ⟨L, hL, _hnear, J, hJball, hJsep, hJcover, hJclass⟩ :=
    hcover o hu hstat henergy hbase hnot
  let P (z : EuclideanSpace ℝ (Fin d)) : Prop :=
    sSup ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
      ball z (2 * τ)) < M - ξ / 2
  let E := J.filter P
  let F := J.filter (fun z => ¬ P z)
  have hEJ : E ⊆ J := Finset.filter_subset _ _
  have hFJ : F ⊆ J := Finset.filter_subset _ _
  have hunion : E ∪ F = J := by
    ext z
    simp only [E, F, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro z hzE hzF
    exact (Finset.mem_filter.mp hzF).2 (Finset.mem_filter.mp hzE).2
  have hsep (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ J)
      (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ J) (hne : z ≠ w) :
      τ ≤ dist z w := by
    have hh := hJsep hz hw hne
    change ENNReal.ofReal τ < edist z w at hh
    rw [edist_dist] at hh
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ.le).mp hh).le
  have hcard : (J.card : ℝ) ≤ C := by
    have hh := Finset.card_le_pow_of_separated_closedBall J o
      (R := 1) (by norm_num) hτ (fun z hz => (hJball hz).le) hsep
    simpa only [C, mul_one, finrank_euclideanSpace_fin] using hh
  have hFnear (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ F) :
      infDist z (AffineSubspace.mk' o L : Set (EuclideanSpace ℝ (Fin d))) ≤ 3 * τ := by
    have hnp := (Finset.mem_filter.mp hz).2
    exact ((hJclass z (hFJ hz)).2.resolve_left hnp).le
  have hf := F.sum_pow_le_of_separated_near_lower_rank_affine o L hτ hτhalf hL
    (fun z hz => (hJball (hFJ hz)).le.trans (by norm_num : (1 : ℝ) ≤ 3))
    (fun z hz w hw hne => hsep z (hFJ hz) w (hFJ hw) hne) hFnear
  simp only [finrank_euclideanSpace_fin] at hf
  have he : (∑ _z ∈ E, (2 * τ) ^ k) ≤ C := by
    have hr1 : 2 * τ ≤ 1 := by linarith only [hτ10]
    calc
      (∑ _z ∈ E, (2 * τ) ^ k) ≤ ∑ _z ∈ E, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        exact pow_le_one₀ (by positivity) hr1
      _ = (E.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ J.card := by exact_mod_cast Finset.card_le_card hEJ
      _ ≤ C := hcard
  refine ⟨E, F, hdisj, ?_, ?_, ?_, ?_, he, hf.trans_lt hsmall, ?_⟩
  · simpa only [hunion] using hJball
  · simpa only [hunion] using hJcover
  · intro z hz
    rw [hunion] at hz
    simpa only [show 20 * (2 * τ) = 40 * τ by ring] using (hJclass z hz).1
  · intro z hz
    have hh := (Finset.mem_filter.mp hz).2
    change P z at hh
    dsimp only [P] at hh
    simpa only [show 16 * (2 * τ) = 32 * τ by ring] using hh
  · intro I x s R hR hballs hmeet hsub
    let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hp := Metric.tsum_pow_le_card_mul_of_disjoint_ball_meets_finset
      (E ∪ F) x s o hR hballs hmeet hsub k
    rw [hunion] at hp
    have hc : (J.card : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
    calc
      (∑' i, ENNReal.ofReal (s i) ^ k) ≤ J.card * ENNReal.ofReal R ^ k := hp
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal R ^ k := mul_le_mul_left hc _

variable {d n : ℕ}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private def shiftedAnchorRadialGapConstant (d : ℕ) : ℝ :=
  (d : ℝ) / (4 * ((15 : ℝ) ^ (-(d : ℝ)) - (16 : ℝ) ^ (-(d : ℝ))) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 15))

private theorem shiftedAnchorRadialGapConstant_pos (hd : 0 < d) :
    0 < shiftedAnchorRadialGapConstant d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (16 : ℝ) ^ (-(d : ℝ)) < (15 : ℝ) ^ (-(d : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos hd')
  have hV : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 15) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  exact div_pos hd' (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) hV)

/-- The original radius-16 supremum controls the actual anchor and gives
radial symmetry on radius 15 through the window `[15,16]`. This is private
First Scale mechanics over the accepted arbitrary-window radial estimate. -/
private theorem original_near_maximal_anchor_upper_and_radial
    (o z : EuclideanSpace ℝ (Fin d))
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20))
    (h : IsDomainStationary hu) (hd : 0 < d) (hz : z ∈ ball o 1)
    {κ σ : ℝ}
    (hanchor :
      sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) - 2 * κ ≤
        regularizedDirichletEnergy hu z 1)
    (hsmall : shiftedAnchorRadialGapConstant d * (2 * κ) < σ) :
    regularizedDirichletEnergy hu z 12 ≤
        sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) ∧
      IsQuantitativelySymmetric hu 0 σ z 15 := by
  have hb : BddAbove ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) := by
    refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ *
      (∫ y in ball o 20, weakEnergyDensity hu y), ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using norm_regularizedDirichletEnergy_le hu y 16)
  have h16 : regularizedDirichletEnergy hu z 16 ≤
      sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) :=
    le_csSup hb ⟨z, hz, rfl⟩
  have hball16 : ball z 16 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hzo : dist z o < 1 := hz
    linarith only [hzo]
  have hmono := h.monotoneOn_regularizedDirichletEnergy
    measurableSet_ball isBounded_ball z hball16
  have h12 : regularizedDirichletEnergy hu z 12 ≤
      regularizedDirichletEnergy hu z 16 :=
    hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have h1_15 : regularizedDirichletEnergy hu z 1 ≤
      regularizedDirichletEnergy hu z 15 :=
    hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hdrop : regularizedDirichletEnergy hu z 16 -
      regularizedDirichletEnergy hu z 15 ≤ 2 * κ := by
    linarith only [h16, hanchor, h1_15]
  refine ⟨h12.trans h16, ?_⟩
  have hrad := h.radial_average_le_regularizedDirichletEnergy_sub hd
    measurableSet_ball isBounded_ball z (by norm_num : (0 : ℝ) < 15)
    (by norm_num : (15 : ℝ) < 16) hball16
  rw [Measure.addHaar_real_ball_center] at hrad
  change (⨍ y in ball z 15, ‖weakDifferential hu y (y - z)‖ ^ 2) ≤
    shiftedAnchorRadialGapConstant d * (regularizedDirichletEnergy hu z 16 -
      regularizedDirichletEnergy hu z 15) at hrad
  rw [isQuantitativelySymmetric_zero_iff]
  refine ⟨by norm_num, (ball_subset_ball (by norm_num)).trans hball16, ?_⟩
  exact (hrad.trans (mul_le_mul_of_nonneg_left hdrop
    (shiftedAnchorRadialGapConstant_pos hd).le)).trans_lt hsmall


private theorem original_whole_cells_with_shifted_plane
    (o a : EuclideanSpace ℝ (Fin d))
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {τ M ξ : ℝ} (hτ : 0 < τ) (hτ10 : τ ≤ 1 / 10) (hξ : 0 < ξ)
    (hnear : ∀ y ∈ ball o (1 + 2 * τ),
      M - ξ < regularizedDirichletEnergy hu y 8 →
        infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ) :
    ∃ J : Finset (EuclideanSpace ℝ (Fin d)),
      (J : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
      Metric.IsSeparated (ENNReal.ofReal τ) (J : Set (EuclideanSpace ℝ (Fin d))) ∧
      ball o 1 ⊆ ⋃ z ∈ J, ball z (2 * τ) ∧
      ∀ z ∈ J, ball z (40 * τ) ⊆ ball o 20 ∧
        ((sSup ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
          ball z (2 * τ)) < M - ξ / 2) ∨
          infDist z (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < 3 * τ) := by
  classical
  obtain ⟨C, hCo, hC, hsep, hcover⟩ :=
    Metric.exists_finite_separated_cover_of_totallyBounded
      (ε := Real.toNNReal τ) (Real.toNNReal_pos.mpr hτ)
      ((isCompact_closedBall o 1).totallyBounded.subset ball_subset_closedBall)
  refine ⟨hC.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hCo
  · simpa only [Set.Finite.coe_toFinset, ENNReal.ofReal] using hsep
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := hcover hy
    have hdist : dist y z ≤ τ := by
      change edist y z ≤ ENNReal.ofReal τ at hyz
      exact (edist_le_ofReal hτ.le).mp hyz
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hC.mem_toFinset.mpr hz,
      hdist.trans_lt (by linarith only [hτ])⟩⟩
  · intro z hz
    have hzo : dist z o < 1 := hCo (hC.mem_toFinset.mp hz)
    refine ⟨?_, ?_⟩
    · apply ball_subset_ball'
      linarith only [hzo, hτ10]
    · have hinner (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ ball z (2 * τ)) :
          y ∈ ball o (1 + 2 * τ) := by
        have hyz : dist y z < 2 * τ := hy
        exact (dist_triangle y z o).trans_lt (by linarith only [hyz, hzo])
      by_cases hhigh : ∃ y ∈ ball z (2 * τ),
          M - ξ < regularizedDirichletEnergy hu y 8
      · right
        obtain ⟨y, hy, he⟩ := hhigh
        have hn := hnear y (hinner y hy) he
        have hyz : dist z y < 2 * τ := by simpa only [mem_ball, dist_comm] using hy
        exact (infDist_le_infDist_add_dist (x := z) (y := y)).trans_lt
          (by linarith only [hn, hyz])
      · left
        have hgap (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ ball z (2 * τ)) :
            regularizedDirichletEnergy hu y (32 * τ) ≤ M - ξ := by
          have h8 : regularizedDirichletEnergy hu y 8 ≤ M - ξ :=
            le_of_not_gt (fun he => hhigh ⟨y, hy, he⟩)
          have hball8 : ball y 8 ⊆ ball o 20 := by
            apply ball_subset_ball'
            have hyo : dist y o < 1 + 2 * τ := hinner y hy
            linarith only [hyo, hτ10]
          have hr8 : 32 * τ ≤ 8 := by linarith only [hτ10]
          exact (h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball
            y hball8 ⟨by positivity, hr8⟩ ⟨by norm_num, le_rfl⟩ hr8).trans h8
        have hne : ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
            ball z (2 * τ)).Nonempty :=
          (Metric.nonempty_ball.mpr (by positivity : 0 < 2 * τ)).image _
        have hs : sSup ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
            ball z (2 * τ)) ≤ M - ξ := by
          apply csSup_le hne
          rintro _ ⟨y, hy, rfl⟩
          exact hgap y hy
        exact hs.trans_lt (by linarith only [hξ])


/-- A near-maximal anchor in the ORIGINAL unit ball supplies every radial
input for the shifted energy-drop branch. The output still covers that original
unit ball and uses its original radius-16 supremum and source. All positive
tolerances precede the map, target dimension, rank and anchor. -/
theorem exists_original_baseline_shifted_anchor_whole_ball_cover_tolerances
    (d : ℕ) (hd : 0 < d)
    {Λ τ β : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 < τ) (hτ10 : τ ≤ 1 / 10) (hβ : 0 < β) :
    ∃ κ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} (o a : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
        IsDomainStationary hu →
        (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
        a ∈ ball o 1 → ∀ {k : ℕ},
        let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
        M - 2 * κ ≤ regularizedDirichletEnergy hu a 1 →
        ¬ IsQuantitativelySymmetric hu k β a 4 →
        ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
          (∀ y ∈ ball o (1 + 2 * τ), M - ξ < regularizedDirichletEnergy hu y 8 →
            infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ) ∧
          ∃ J : Finset (EuclideanSpace ℝ (Fin d)),
            (J : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            Metric.IsSeparated (ENNReal.ofReal τ)
              (J : Set (EuclideanSpace ℝ (Fin d))) ∧
            ball o 1 ⊆ ⋃ z ∈ J, ball z (2 * τ) ∧
            ∀ z ∈ J, ball z (40 * τ) ⊆ ball o 20 ∧
              ((sSup ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
                ball z (2 * τ)) < M - ξ / 2) ∨
                infDist z (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < 3 * τ) := by
  obtain ⟨δ, hδ, ξ, hξ, hloc⟩ :=
    exists_shifted_localization_tolerances d hd hΛ hτ hτ10 hβ
  let G := shiftedAnchorRadialGapConstant d
  have hG : 0 < G := shiftedAnchorRadialGapConstant_pos hd
  let κ := δ / (4 * G)
  have hκ : 0 < κ := div_pos hδ (mul_pos (by norm_num) hG)
  have hsmall : shiftedAnchorRadialGapConstant d * (2 * κ) < δ := by
    have heq : G * (2 * κ) = δ / 2 := by
      dsimp only [κ]
      field_simp [hG.ne']
      ring
    change G * (2 * κ) < δ
    rw [heq]
    linarith only [hδ]
  refine ⟨κ, hκ, ξ, hξ, ?_⟩
  intro n o a u hu h henergy ha k
  dsimp only
  intro hanchor hnot
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  obtain ⟨hcentral, hbase⟩ :=
    original_near_maximal_anchor_upper_and_radial o a hu h hd ha hanchor hsmall
  have h15 : ball a 15 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hao : dist a o < 1 := ha
    linarith only [hao]
  let hv (j : Fin n) := (hu j).restrict isOpen_ball h15
  have hstat : IsDomainStationary hv := h.restrict measurableSet_ball isOpen_ball h15
  have henergyv : (∫ y in ball a 15, weakEnergyDensity hv y) ≤ Λ := by
    simp only [hv, weakEnergyDensity_restrict]
    exact (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Filter.Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Filter.Eventually.of_forall h15)).trans henergy
  have heq (y : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
      (hquery : ball y r ⊆ ball a 15) :
      regularizedDirichletEnergy hv y r = regularizedDirichletEnergy hu y r :=
    regularizedDirichletEnergy_restrict measurableSet_ball isOpen_ball h15 hu y hr hquery
  have hcentralv : regularizedDirichletEnergy hv a 12 ≤ M := by
    rw [heq a (by norm_num) (ball_subset_ball (by norm_num))]
    exact hcentral
  have hbasev : IsQuantitativelySymmetric hv 0 δ a 15 := by
    obtain ⟨hr, _, P, hP, hs⟩ := hbase
    refine ⟨hr, Subset.rfl, P, hP, ?_⟩
    simpa only [hv, weakSymmetryEnergy_restrict] using hs
  have hnotv : ¬ IsQuantitativelySymmetric hv k β a 4 := by
    rintro ⟨hr, hq, P, hP, hs⟩
    apply hnot
    refine ⟨hr, hq.trans h15, P, hP, ?_⟩
    simpa only [hv, weakSymmetryEnergy_restrict] using hs
  obtain ⟨L, hL, hnearv⟩ := hloc a hv hstat henergyv hcentralv hbasev hnotv
  have hnear (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ ball o (1 + 2 * τ))
      (he : M - ξ < regularizedDirichletEnergy hu y 8) :
      infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ := by
    have hya : y ∈ ball a (2 + 2 * τ) := by
      have hyo : dist y o < 1 + 2 * τ := hy
      have hoa : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
      exact (dist_triangle y o a).trans_lt (by linarith only [hyo, hoa])
    apply hnearv y hya
    rw [heq y (by norm_num)]
    · exact he
    · apply ball_subset_ball'
      have hya' : dist y a < 2 + 2 * τ := hya
      linarith only [hya', hτ10]
  obtain ⟨J, hJo, hsep, hcover, hclass⟩ :=
    original_whole_cells_with_shifted_plane o a h L hτ hτ10 hξ hnear
  exact ⟨L, hL, hnear, J, hJo, hsep, hcover, hclass⟩


/-- A near-maximal shifted anchor yields an original-source whole-ball energy
drop cover with small exceptional content. Geometry is chosen before the
analytic tolerances, which precede the map, rank and anchor. -/
theorem exists_original_baseline_shifted_anchor_energy_drop_content_cover
    (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧ ∃ C > (0 : ℝ),
      ∀ {Λ β : ℝ}, 0 ≤ Λ → 0 < β →
        ∃ κ > (0 : ℝ), ∃ ξ > (0 : ℝ),
          ∀ {n : ℕ} (o a : EuclideanSpace ℝ (Fin d))
            {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
            (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
            IsDomainStationary hu →
            (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
            a ∈ ball o 1 → ∀ {k : ℕ},
            let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
            M - 2 * κ ≤ regularizedDirichletEnergy hu a 1 →
            ¬ IsQuantitativelySymmetric hu k β a 4 →
            ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
              Disjoint E F ∧
              (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
              ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
              (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
              (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
                ball z r) < M - ξ) ∧
              (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < η ∧
              ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
                {R : ℝ}, 0 ≤ R →
                Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
                (∀ i, (ball (x i) (s i / 2) ∩
                  (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
                (∀ i, ball (x i) (s i) ⊆ ball o R) →
                ∑' i, ENNReal.ofReal (s i) ^ k ≤ ENNReal.ofReal C * ENNReal.ofReal R ^ k := by
  classical
  let τ : ℝ := min (1 / 64) (η / (4 * ((98 : ℝ) ^ d + 1)))
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hτ64 : τ ≤ 1 / 64 := min_le_left _ _
  have hτ10 : τ ≤ 1 / 10 := by linarith only [hτ64]
  have hτhalf : τ ≤ 1 / 2 := by linarith only [hτ10]
  let C : ℝ := (1 + 2 / τ) ^ d
  have hC : 0 < C := by dsimp only [C]; positivity
  have hsmall : 2 * (98 : ℝ) ^ d * τ < η := by
    have hh : τ * (4 * ((98 : ℝ) ^ d + 1)) ≤ η :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hp : 0 < (98 : ℝ) ^ d := by positivity
    nlinarith only [hh, hp, hτ]
  refine ⟨2 * τ, by positivity, by linarith only [hτ64], C, hC, ?_⟩
  intro Λ β hΛ hβ
  obtain ⟨κ, hκ, ξ, hξ, hcover⟩ :=
    exists_original_baseline_shifted_anchor_whole_ball_cover_tolerances
      d hd hΛ hτ hτ10 hβ
  refine ⟨κ, hκ, ξ / 2, by positivity, ?_⟩
  intro n o a u hu hstat henergy ha k
  dsimp only
  intro hanchor hnot
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  obtain ⟨L, hL, _hnear, J, hJball, hJsep, hJcover, hJclass⟩ :=
    hcover o a hu hstat henergy ha hanchor hnot
  let P (z : EuclideanSpace ℝ (Fin d)) : Prop :=
    sSup ((fun y => regularizedDirichletEnergy hu y (32 * τ)) ''
      ball z (2 * τ)) < M - ξ / 2
  let E := J.filter P
  let F := J.filter (fun z => ¬ P z)
  have hEJ : E ⊆ J := Finset.filter_subset _ _
  have hFJ : F ⊆ J := Finset.filter_subset _ _
  have hunion : E ∪ F = J := by
    ext z
    simp only [E, F, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro z hzE hzF
    exact (Finset.mem_filter.mp hzF).2 (Finset.mem_filter.mp hzE).2
  have hsep (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ J)
      (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ J) (hne : z ≠ w) :
      τ ≤ dist z w := by
    have hh := hJsep hz hw hne
    change ENNReal.ofReal τ < edist z w at hh
    rw [edist_dist] at hh
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ.le).mp hh).le
  have hcard : (J.card : ℝ) ≤ C := by
    have hh := Finset.card_le_pow_of_separated_closedBall J o
      (R := 1) (by norm_num) hτ (fun z hz => (hJball hz).le) hsep
    simpa only [C, mul_one, finrank_euclideanSpace_fin] using hh
  have hFnear (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ F) :
      infDist z (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) ≤ 3 * τ := by
    have hnp := (Finset.mem_filter.mp hz).2
    exact ((hJclass z (hFJ hz)).2.resolve_left hnp).le
  have hFanchor (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ F) : dist z a ≤ 3 := by
    have hzo : dist z o < 1 := hJball (hFJ hz)
    have hoa : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
    exact (dist_triangle z o a).trans (by linarith only [hzo.le, hoa.le])
  have hf := F.sum_pow_le_of_separated_near_lower_rank_affine a L hτ hτhalf hL
    hFanchor
    (fun z hz w hw hne => hsep z (hFJ hz) w (hFJ hw) hne) hFnear
  simp only [finrank_euclideanSpace_fin] at hf
  have he : (∑ _z ∈ E, (2 * τ) ^ k) ≤ C := by
    have hr1 : 2 * τ ≤ 1 := by linarith only [hτ10]
    calc
      (∑ _z ∈ E, (2 * τ) ^ k) ≤ ∑ _z ∈ E, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        exact pow_le_one₀ (by positivity) hr1
      _ = (E.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ J.card := by exact_mod_cast Finset.card_le_card hEJ
      _ ≤ C := hcard
  refine ⟨E, F, hdisj, ?_, ?_, ?_, ?_, he, hf.trans_lt hsmall, ?_⟩
  · simpa only [hunion] using hJball
  · simpa only [hunion] using hJcover
  · intro z hz
    rw [hunion] at hz
    simpa only [show 20 * (2 * τ) = 40 * τ by ring] using (hJclass z hz).1
  · intro z hz
    have hh := (Finset.mem_filter.mp hz).2
    change P z at hh
    dsimp only [P] at hh
    simpa only [show 16 * (2 * τ) = 32 * τ by ring] using hh
  · intro I x s R hR hballs hmeet hsub
    let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hp := Metric.tsum_pow_le_card_mul_of_disjoint_ball_meets_finset
      (E ∪ F) x s o hR hballs hmeet hsub k
    rw [hunion] at hp
    have hc : (J.card : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
    calc
      (∑' i, ENNReal.ofReal (s i) ^ k) ≤ J.card * ENNReal.ofReal R ^ k := hp
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal R ^ k := mul_le_mul_left hc _


end DeGiorgi
