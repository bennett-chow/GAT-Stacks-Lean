/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.GramPlane
import HarmonicMaps.Geometry.AffineLeastSquares
import HarmonicMaps.Analysis.Sobolev.WeakDifferentialL2
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Analysis.Sobolev.EnergyDrop
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import HarmonicMaps.QuantitativeStratification.SymmetryScale

/-!
# Map-selected affine Gram planes and stationary spatial fit

Actual weak derivatives select a tangential minimizer before projecting the
radial datum to its normal image. Actual symmetry and nonsymmetry give the
frame bound, score and anchor before stationarity. Domain stationarity bounds
the residual by energy drop. The arbitrary outer-radius primary retains an explicit B5 source
margin; the original radius-ten API is a thin specialization with the same type.
Source: working2026-10-26-v81, Chapter7, Gram-plane selection corollaries.
No identification with the earlier annular selection or carrier is asserted.
-/

open Set Metric MeasureTheory Module
open scoped BigOperators NNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Select a measure-independent affine plane from the actual weak derivative
on one admissible ball. The direction minimizes tangential energy; its normal
coercivity and exact orthogonality give a pointwise squared residual bound.

The anchor is expressed relative to the original center `a` and is obtained by
projecting the actual radial L2 datum. The comparison point is arbitrary and
the integral remains over `ball a r`. No division by `α` occurs, so `α = 0`
is permitted. The strict rank condition prevents a vacuous larger-frame
hypothesis; rank zero is included, while the full-rank choice is elementary
and separate. -/
theorem exists_minimizing_affine_plane_of_directional_energy_lower_bound
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (a : E) (r : ℝ) (hball : ball a r ⊆ Ω)
    {k : ℕ} (hk : k < d) (α : ℝ≥0)
    (hframe : ∀ w : Fin (k + 1) → E, Orthonormal ℝ w →
      (α : ℝ) ≤ ∑ i, ∫ y in ball a r, ‖weakDifferential hu y (w i)‖ ^ 2) :
    let A := weakDifferentialToL2 hu (ball a r) hball
    let b := weakRadialL2Datum hu a r hball
    ∃ (P : Submodule ℝ E) (z : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball a r, weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball a r, weakTangentialEnergyDensity hu Q y) ∧
      (∀ p ∈ P, ∀ v ∈ Pᗮ,
        (∫ y in ball a r, ⟪weakDifferential hu y p, weakDifferential hu y v⟫) = 0) ∧
      (∀ v ∈ Pᗮ, ((α : ℝ) / ((k : ℝ) + 1)) * ‖v‖ ^ 2 ≤
        ∫ y in ball a r, ‖weakDifferential hu y v‖ ^ 2) ∧
      z - a ∈ Pᗮ ∧
      A (z - a) = (Pᗮ.map A.toLinearMap).starProjection b ∧
      ∀ x : E,
        ((α : ℝ) / ((k : ℝ) + 1)) * infDist x (AffineSubspace.mk' z P : Set E) ^ 2 ≤
          ∫ y in ball a r, ‖weakDifferential hu y (x - y)‖ ^ 2 := by
  classical
  let A := weakDifferentialToL2 hu (ball a r) hball
  let b := weakRadialL2Datum hu a r hball
  have hk' : k < finrank ℝ E := by simpa only [finrank_euclideanSpace_fin] using hk
  have hframeA (w : Fin (k + 1) → E) (hw : Orthonormal ℝ w) :
      (α : ℝ) ≤ ∑ i, ‖A (w i)‖ ^ 2 := by
    simpa only [A, norm_weakDifferentialToL2_sq] using hframe w hw
  obtain ⟨P, hP, ⟨w, hw, hspan, hminimal⟩, horth, hnormal⟩ :=
    A.exists_minimizing_plane_of_frame_energy_lower_bound hk' α hframeA
  have hPenergy : (∫ y in ball a r, weakTangentialEnergyDensity hu P y) =
      ∑ i, ∫ y in ball a r, ‖weakDifferential hu y (w i)‖ ^ 2 := by
    rw [← hspan]
    exact integral_weakTangentialEnergyDensity_span_eq_frame_sum hu a r hball w hw
  have hmin (Q : Submodule ℝ E) (hQ : finrank ℝ Q = k) :
      (∫ y in ball a r, weakTangentialEnergyDensity hu P y) ≤
        ∫ y in ball a r, weakTangentialEnergyDensity hu Q y := by
    let bQ : OrthonormalBasis (Fin k) ℝ Q :=
      (stdOrthonormalBasis ℝ Q).reindex (finCongr hQ)
    let v : Fin k → E := fun i => (bQ i : E)
    have hv : Orthonormal ℝ v := by
      simpa only [v, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Function.comp_def] using
        bQ.orthonormal.comp_linearIsometry Q.subtypeₗᵢ
    have hspanQ : Submodule.span ℝ (range v) = Q := by
      apply (Submodule.span_range_subtype_eq_top_iff Q (fun i => (bQ i).property)).mp
      exact bQ.toBasis.span_eq
    have hQenergy : (∫ y in ball a r, weakTangentialEnergyDensity hu Q y) =
        ∑ i, ∫ y in ball a r, ‖weakDifferential hu y (v i)‖ ^ 2 := by
      rw [← hspanQ]
      exact integral_weakTangentialEnergyDensity_span_eq_frame_sum hu a r hball v hv
    rw [hPenergy, hQenergy]
    simpa only [A, norm_weakDifferentialToL2_sq] using hminimal v hv
  have hβ : 0 ≤ (α : ℝ) / ((k : ℝ) + 1) := by positivity
  let σ : ℝ≥0 := ⟨Real.sqrt ((α : ℝ) / ((k : ℝ) + 1)), Real.sqrt_nonneg _⟩
  have hσsq : (σ : ℝ) ^ 2 = (α : ℝ) / ((k : ℝ) + 1) := Real.sq_sqrt hβ
  have hcoercive (v : E) (hv : v ∈ Pᗮ) : (σ : ℝ) * ‖v‖ ≤ ‖A v‖ := by
    apply (sq_le_sq₀ (mul_nonneg σ.coe_nonneg (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, hσsq]
    exact hnormal v hv
  obtain ⟨v₀, hv₀, hAv₀, hresidual⟩ :=
    A.exists_affinePlane_residual_bound_of_orthogonal_images P σ horth hcoercive b
  refine ⟨P, a + v₀, hP, hmin, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    simpa only [A, inner_weakDifferentialToL2] using horth p hp v hv
  · intro v hv
    simpa only [A, norm_weakDifferentialToL2_sq] using hnormal v hv
  · simpa only [add_sub_cancel_left] using hv₀
  · simpa only [add_sub_cancel_left] using hAv₀
  · intro x
    have hdist : infDist (x - a) (AffineSubspace.mk' v₀ P : Set E) =
        infDist x (AffineSubspace.mk' (a + v₀) P : Set E) := by
      simp only [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal]
      congr 2
      abel
    have hsq := (sq_le_sq₀
      (mul_nonneg σ.coe_nonneg (infDist_nonneg :
        0 ≤ infDist (x - a) (AffineSubspace.mk' v₀ P : Set E)))
      (norm_nonneg _)).mpr (hresidual (x - a))
    rw [mul_pow, hσsq, hdist] at hsq
    calc
      ((α : ℝ) / ((k : ℝ) + 1)) *
          infDist x (AffineSubspace.mk' (a + v₀) P : Set E) ^ 2 ≤
          ‖A (x - a) - b‖ ^ 2 := hsq
      _ = ∫ y in ball a r, ‖weakDifferential hu y (x - y)‖ ^ 2 := by
        simpa only [A, b] using norm_weakDifferentialToL2_sub_radial_sq hu a r hball x

/-- Outer symmetry and inner nonsymmetry select one affine Gram plane with
strict score and a controlled normal anchor. The raw residual bound holds
for every comparison point, before any spatial fitting measure. -/
theorem exists_minimizing_affine_plane_of_outer_symmetry
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    {a : E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (houter : IsQuantitativelySymmetric hu k δ a R)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε a r)
    (hδ : 2 * (R / r) ^ d * δ ≤ ε / 4) :
    ∃ (P : Submodule ℝ E) (z : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball a r, weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball a r, weakTangentialEnergyDensity hu Q y) ∧
      z - a ∈ Pᗮ ∧
      weakSymmetryEnergy hu P a r < 7 * (R / r) ^ d * δ ∧
      ‖z - a‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε ∧
      ∀ ξ : E,
        (ε * volume.real (ball a r) / (6 * r ^ 2 * ((k : ℝ) + 1))) *
          infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2 ≤
            ∫ y in ball a r, ‖weakDifferential hu y (ξ - y)‖ ^ 2 := by
  classical
  have hball : ball a r ⊆ Ω := (ball_subset_ball hrR).trans houter.2.1
  obtain ⟨Q, hQ, hscoreQ⟩ := houter.2.2
  have hratio : 0 < (R / r) ^ d := pow_pos (div_pos (hr.trans_le hrR) hr) d
  have hinner : weakSymmetryEnergy hu Q a r < (R / r) ^ d * δ :=
    (weakSymmetryEnergy_le_scale_ratio hu Q a hr hrR houter.2.1).trans_lt
      (mul_lt_mul_of_pos_left hscoreQ hratio)
  have hrad : (⨍ y in ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      2 * (R / r) ^ d * δ := by
    have hh := (radial_average_le_two_mul_weakSymmetryEnergy hu Q a hball).trans
      (mul_le_mul_of_nonneg_left hinner.le (by norm_num : (0 : ℝ) ≤ 2))
    simpa only [mul_assoc] using hh
  let V := volume.real (ball a r)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume a hr).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  let α : ℝ≥0 := ⟨ε * V / (6 * r ^ 2), by positivity⟩
  have hframe (w : Fin (k + 1) → E) (hw : Orthonormal ℝ w) :
      (α : ℝ) ≤ ∑ i, ∫ y in ball a r, ‖weakDifferential hu y (w i)‖ ^ 2 :=
    frame_energy_lower_bound_of_not_quantitativelySymmetric hu hr hball hn
      (hrad.trans hδ) w hw
  obtain ⟨P, z, hP, hmin, _, _, hz, _, hfit⟩ :=
    exists_minimizing_affine_plane_of_directional_energy_lower_bound
      hu a r hball hk α hframe
  have hβ : (α : ℝ) / ((k : ℝ) + 1) = ε * V / (6 * r ^ 2 * ((k : ℝ) + 1)) := by
    change (ε * V / (6 * r ^ 2)) / ((k : ℝ) + 1) = _
    rw [div_div]
  have hscore : weakSymmetryEnergy hu P a r < 7 * (R / r) ^ d * δ := by
    have hh := (weakSymmetryEnergy_le_seven_mul_of_tangential_integral_le
      hu P Q a hball (hmin Q hQ)).trans_lt
      (mul_lt_mul_of_pos_left hinner (by norm_num : (0 : ℝ) < 7))
    simpa only [mul_assoc] using hh
  have hanchor : ‖z - a‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε := by
    have hbase := hfit a
    rw [hβ, AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal,
      show a - z = -(z - a) by abel, map_neg,
      Pᗮ.starProjection_eq_self_iff.mpr hz, norm_neg] at hbase
    have heq (y : E) : ‖weakDifferential hu y (a - y)‖ ^ 2 =
        ‖weakDifferential hu y (y - a)‖ ^ 2 := by
      rw [show a - y = -(y - a) by abel, map_neg, norm_neg]
    simp_rw [heq] at hbase
    let J := ∫ y in ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2
    have hravg : V⁻¹ * J ≤ 2 * (R / r) ^ d * δ := by
      simpa only [setAverage_eq, smul_eq_mul, V, J] using hrad
    have hint : J ≤ (2 * (R / r) ^ d * δ) * V := by
      have hh := mul_le_mul_of_nonneg_right hravg hV.le
      have hcancel : (V⁻¹ * J) * V = J := by field_simp
      rwa [hcancel] at hh
    have hbound : (ε * V / (6 * r ^ 2 * ((k : ℝ) + 1))) * ‖z - a‖ ^ 2 ≤
        (2 * (R / r) ^ d * δ) * V := hbase.trans hint
    have hden : 0 < 6 * r ^ 2 * ((k : ℝ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbound hden.le
    have hcancel : ((ε * V / (6 * r ^ 2 * ((k : ℝ) + 1))) * ‖z - a‖ ^ 2) *
        (6 * r ^ 2 * ((k : ℝ) + 1)) = ε * V * ‖z - a‖ ^ 2 := by field_simp
    rw [hcancel] at hmul
    have hnormalized : ε * ‖z - a‖ ^ 2 ≤
        12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 := by
      apply (mul_le_mul_iff_left₀ hV).mp
      nlinarith only [hmul]
    apply (le_div_iff₀ hε).mpr
    simpa only [mul_comm] using hnormalized
  refine ⟨P, z, hP, hmin, hz, hscore, hanchor, ?_⟩
  intro ξ
  simpa only [hβ, V] using hfit ξ


/-- A stationary map selects one affine plane, independently of any spatial
measure, whose pointwise fit is bounded by the actual regularized energy drop.
The same selected direction retains tangential minimality on the original
`B₂(0)`. The only larger-source requirement is `B₅(0) ⊆ Ω`.

The proper-rank hypothesis already implies positive source dimension; no
redundant `0 < d` premise is required. The nonnegative frame constant remains
on the left, so no positivity assumption or division by `α` is introduced. -/
theorem IsDomainStationary.exists_minimizing_affine_plane_pointwise_energyDrop
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : ball (0 : E) 5 ⊆ Ω)
    {k : ℕ} (hk : k < d) (α : ℝ≥0)
    (hframe : ∀ w : Fin (k + 1) → E, Orthonormal ℝ w →
      (α : ℝ) ≤ ∑ i, ∫ y in ball (0 : E) 2, ‖weakDifferential hu y (w i)‖ ^ 2) :
    ∃ (P : Submodule ℝ E) (z : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball (0 : E) 2, weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball (0 : E) 2, weakTangentialEnergyDensity hu Q y) ∧
      z ∈ Pᗮ ∧
      ∀ x ∈ ball (0 : E) 1,
        ((α : ℝ) / ((k : ℝ) + 1)) * infDist x (AffineSubspace.mk' z P : Set E) ^ 2 ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le k) hk
  have hball2 : ball (0 : E) 2 ⊆ Ω :=
    (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5)).trans hball
  obtain ⟨P, z, hP, hmin, _, _, hz, _, hfit⟩ :=
    exists_minimizing_affine_plane_of_directional_energy_lower_bound
      hu 0 2 hball2 hk α hframe
  refine ⟨P, z, hP, hmin, ?_, ?_⟩
  · simpa only [sub_zero] using hz
  · intro x hx
    exact (hfit x).trans
      (h.integral_radial_residual_le_energyDrop hd hΩ hΩb hball hx)

end DeGiorgi
end

open Set Metric MeasureTheory Module
open scoped BigOperators NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}



/-- Actual outer symmetry at any radius `R ≥ 2` and inner nonsymmetry on
`B₂` select one map-dependent affine plane. The SAME direction minimizes the
inner tangential integral and has a STRICT original-center score bound with
factor `(R / 2)^d`. Its normal anchor and pointwise energy-drop fit retain the
explicit unit constants.

The separate `B₅ ⊆ Ω` hypothesis supplies the pointwise drop support even
when the outer symmetry radius is smaller than five. In particular `R = 2`
uses symmetry and nonsymmetry on the SAME ball; no larger symmetry hypothesis
is then imposed. -/
theorem IsDomainStationary.exists_affine_gram_plane_of_outer_symmetry
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hball5 : ball (0 : E) 5 ⊆ Ω) {R : ℝ} (hR : 2 ≤ R)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    (houter : IsQuantitativelySymmetric hu k δ 0 R)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε 0 2)
    (hδ : 2 * (R / 2) ^ d * δ ≤ ε / 4) :
    ∃ (P : Submodule ℝ E) (z : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball (0 : E) 2, weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball (0 : E) 2, weakTangentialEnergyDensity hu Q y) ∧
      z ∈ Pᗮ ∧
      weakSymmetryEnergy hu P 0 2 < 7 * (R / 2) ^ d * δ ∧
      ‖z‖ ^ 2 ≤ 48 * ((k : ℝ) + 1) * (R / 2) ^ d * δ / ε ∧
      ∀ x ∈ ball (0 : E) 1,
        (ε * volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
            infDist x (AffineSubspace.mk' z P : Set E) ^ 2 ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) := by
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    exists_minimizing_affine_plane_of_outer_symmetry hu hk hε
      (by norm_num : (0 : ℝ) < 2) hR houter hn hδ
  have hzP : z ∈ Pᗮ := by simpa only [sub_zero] using hz
  have hanchor' : ‖z‖ ^ 2 ≤ 48 * ((k : ℝ) + 1) * (R / 2) ^ d * δ / ε := by
    simpa only [sub_zero, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show 12 * ((k : ℝ) + 1) * (R / 2) ^ d * δ * 4 =
        48 * ((k : ℝ) + 1) * (R / 2) ^ d * δ by ring] using hanchor
  refine ⟨P, z, hP, hmin, hzP, hscore, hanchor', ?_⟩
  intro x hx
  have hpoint := (hfit x).trans
    (h.integral_radial_residual_le_energyDrop ((Nat.zero_le k).trans_lt hk)
      hΩ hΩb hball5 hx)
  simpa only [show (6 : ℝ) * 2 ^ 2 = 24 by norm_num] using hpoint

/-- The original radius-ten selection contract, preserved exactly as a thin
specialization of the arbitrary outer-radius primary. -/
theorem IsDomainStationary.exists_affine_gram_plane_of_symmetry
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    (houter : IsQuantitativelySymmetric hu k δ 0 10)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε 0 2)
    (hδ : 2 * (5 : ℝ) ^ d * δ ≤ ε / 4) :
    ∃ (P : Submodule ℝ E) (z : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball (0 : E) 2, weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball (0 : E) 2, weakTangentialEnergyDensity hu Q y) ∧
      z ∈ Pᗮ ∧
      weakSymmetryEnergy hu P 0 2 ≤ 7 * (5 : ℝ) ^ d * δ ∧
      ‖z‖ ^ 2 ≤ 48 * ((k : ℝ) + 1) * (5 : ℝ) ^ d * δ / ε ∧
      ∀ x ∈ ball (0 : E) 1,
        (ε * volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
            infDist x (AffineSubspace.mk' z P : Set E) ^ 2 ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) := by
  have hball5 : ball (0 : E) 5 ⊆ Ω :=
    (ball_subset_ball (by norm_num : (5 : ℝ) ≤ 10)).trans houter.2.1
  have hδ' : 2 * ((10 : ℝ) / 2) ^ d * δ ≤ ε / 4 := by
    simpa only [show (10 : ℝ) / 2 = 5 by norm_num] using hδ
  have hh := h.exists_affine_gram_plane_of_outer_symmetry hΩ hΩb hball5
    (by norm_num : (2 : ℝ) ≤ 10) hk hε houter hn hδ'
  simp only [show (10 : ℝ) / 2 = 5 by norm_num] at hh
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ := hh
  exact ⟨P, z, hP, hmin, hz, hscore.le, hanchor, hfit⟩

end DeGiorgi
end
