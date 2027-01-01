/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.SymmetryScale
import HarmonicMaps.QuantitativeStratification.EnergySymmetry
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.Analysis.Sobolev.MovingSpatialEnergy
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Two-way symmetry transfer with an explicit radius threshold

Two-way same-plane transfer, with explicit coefficients,
actual radial-energy budgets and arbitrary-ball scaling. Both directions share
fixed-plane recovery and integral-to-average normalization. The moving-center
bridge gives the quantitative comparison and the explicit threshold tending to
zero with the radial-symmetry tolerance.

Source: Chow--Jiang--Naber, working v45, Chapter4.tex,
`l:symmetry_transfer:same_plane` and `t:symmetry_transfer:0_symmetry`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem radial_integral_le_four_mul_symmetry
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (L : Submodule ℝ E) {r : ℝ} (hr : 0 < r) (b : E)
    (hb : b ∈ L) (hbn : ‖b‖ ≤ r / 8) (hball : Metric.ball 0 r ⊆ Ω) :
    (∫ y in Metric.ball b (3 * r / 4), ‖weakDifferential hu y (y - b)‖ ^ 2) ≤
      4 * volume.real (Metric.ball (0 : E) r) * weakSymmetryEnergy hu L 0 r := by
  let hv := fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu j)
  have hpos : MemLp (fun y : E => y) ∞ (volume.restrict (Metric.ball 0 r)) := by
    apply memLp_top_of_bound (by fun_prop) r
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (show ‖y‖ < r by simpa only [Metric.mem_ball, dist_zero_right] using hy).le
  have hperp : IntegrableOn (fun y => ‖weakDifferential hu y (Lᗮ.starProjection y)‖ ^ 2)
      (Metric.ball 0 r) := by
    exact (memLp_weakDifferential_apply_of_memLp_top hv
      (Lᗮ.starProjection.comp_memLp' hpos)).norm.integrable_sq
  have ht := ((integrable_weakTangentialEnergyDensity hu L).mono_set hball).const_mul (r ^ 2)
  have hi := ht.add hperp
  have hrad : IntegrableOn (fun y => ‖weakDifferential hu y (y - b)‖ ^ 2)
      (Metric.ball 0 r) :=
    (memLp_weakDifferential_apply_sub hv Metric.isBounded_ball b).norm.integrable_sq
  have hcontain : Metric.ball b (3 * r / 4) ⊆ Metric.ball (0 : E) r := by
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith
  have hmono := setIntegral_mono_set hrad (Eventually.of_forall fun y => sq_nonneg _)
    (Eventually.of_forall fun y hy => hcontain hy)
  have hpoint : (∫ y in Metric.ball (0 : E) r,
      ‖weakDifferential hu y (y - b)‖ ^ 2) ≤
      ∫ y in Metric.ball (0 : E) r, 4 *
        (r ^ 2 * weakTangentialEnergyDensity hu L y +
          ‖weakDifferential hu y (Lᗮ.starProjection y)‖ ^ 2) := by
    apply integral_mono_ae hrad (hi.const_mul 4)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    change ‖weakDifferential hu y (y - b)‖ ^ 2 ≤
      4 * (r ^ 2 * weakTangentialEnergyDensity hu L y +
        ‖weakDifferential hu y (Lᗮ.starProjection y)‖ ^ 2)
    have hyn : ‖y‖ ≤ r :=
      (show ‖y‖ < r by simpa only [Metric.mem_ball, dist_zero_right] using hy).le
    have hvn : ‖L.starProjection y - b‖ ≤ 9 * r / 8 := by
      have hp := L.norm_starProjection_apply_le y
      have hn := norm_sub_le (L.starProjection y) b
      linarith
    have hdir := norm_weakDifferential_apply_sq_le_tangentialEnergyDensity hu L y
      (L.sub_mem (L.starProjection_apply_mem y) hb)
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hvn 2) (weakTangentialEnergyDensity_nonneg hu L y)
    have hvec : y - b = Lᗮ.starProjection y + (L.starProjection y - b) := by
      calc
        y - b = (L.starProjection y + Lᗮ.starProjection y) - b := by
          rw [L.starProjection_add_starProjection_orthogonal]
        _ = _ := by abel
    rw [hvec, map_add]
    have ha := norm_add_sq_real (weakDifferential hu y (Lᗮ.starProjection y))
      (weakDifferential hu y (L.starProjection y - b))
    have hb' := norm_sub_sq_real (weakDifferential hu y (Lᗮ.starProjection y))
      (weakDifferential hu y (L.starProjection y - b))
    have hc := sq_nonneg (‖weakDifferential hu y (Lᗮ.starProjection y) -
      weakDifferential hu y (L.starProjection y - b)‖)
    have hT := mul_nonneg (sq_nonneg r) (weakTangentialEnergyDensity_nonneg hu L y)
    have hN := sq_nonneg ‖weakDifferential hu y (Lᗮ.starProjection y)‖
    nlinarith only [ha, hb', hc, hdir, hs, hT, hN]
  apply hmono.trans (hpoint.trans_eq ?_)
  rw [integral_const_mul, weakSymmetryEnergy, setAverage_eq, smul_eq_mul]
  simp only [sub_zero]
  have hV : volume.real (Metric.ball (0 : E) r) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne'
      (measure_ball_lt_top (μ := (volume : Measure E))).ne).ne'
  field_simp [hV]

private theorem IsDomainStationary.radial_average_le_small_symmetry_and_radial
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : E) 4)}
    (h : IsDomainStationary hu) (hd : 0 < d) (L : Submodule ℝ E)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (b : E) (hb : b ∈ L) (hbn : ‖b‖ ≤ 1 / 2) :
    (⨍ y in Metric.ball b 2, ‖weakDifferential hu y (y - b)‖ ^ 2) ≤
      ((d : ℝ) / (4 * ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) *
        volume.real (Metric.ball b 2))) *
      ((4 / (d : ℝ) * ((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ)))) *
          (4 * volume.real (Metric.ball (0 : E) r) * weakSymmetryEnergy hu L 0 r) +
        4 * ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) *
          (r / 4) ^ (-(d : ℝ)) *
          Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2)) := by
  let t := r / 4
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hball : Metric.ball (0 : E) r ⊆ Metric.ball 0 4 :=
    Metric.ball_subset_ball (by linarith)
  have hsmallNorm : ‖t • b‖ ≤ r / 8 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hh := mul_le_mul_of_nonneg_left hbn ht.le
    dsimp only [t] at hh ⊢
    linarith
  have hsmallBall : Metric.ball (t • b) (3 * r / 4) ⊆ Metric.ball (0 : E) 4 := by
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith
  have hI := radial_integral_le_four_mul_symmetry hu L hr (t • b)
    (L.smul_mem t hb) hsmallNorm hball
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hcoeff : 0 ≤ 4 / (d : ℝ) *
      ((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ))) := by
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (neg_nonpos.mpr hd'.le)
  have hdropSmall := h.regularizedDirichletEnergy_sub_le_radial_energy hd
    measurableSet_ball Metric.isBounded_ball (t • b)
    (by positivity : (0 : ℝ) < r / 2) (by linarith : r / 2 ≤ 3 * r / 4) hsmallBall
  have hsmall := hdropSmall.trans (mul_le_mul_of_nonneg_left hI hcoeff)
  have hmove (q : ℝ) (hq : 0 < q) (hq3 : q ≤ 3) :
      ‖regularizedDirichletEnergy hu b q -
        regularizedDirichletEnergy hu (t • b) (t * q)‖ ≤
      4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) := by
    have hwindow : Metric.closedBall (0 : E) (‖b - 0‖ + q) ⊆ Metric.ball 0 4 := by
      apply Metric.closedBall_subset_ball
      rw [sub_zero]
      linarith
    have hh := h.norm_regularizedDirichletEnergy_sub_contract_center_le
      Metric.isOpen_ball Metric.isBounded_ball 0 b hq ht ht1 hwindow
    simp only [sub_zero, zero_add] at hh
    apply hh.trans
    have hfactor : 0 ≤ 4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) :=
      by positivity
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) ht.le) hfactor
  have hmove2 := hmove 2 (by norm_num) (by norm_num)
  have hmove3 := hmove 3 (by norm_num) (by norm_num)
  have ht2 : t * 2 = r / 2 := by dsimp only [t]; ring
  have ht3 : t * 3 = 3 * r / 4 := by dsimp only [t]; ring
  rw [ht2] at hmove2
  rw [ht3] at hmove3
  have hlarge : regularizedDirichletEnergy hu b 3 - regularizedDirichletEnergy hu b 2 ≤
      (4 / (d : ℝ) * ((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ)))) *
          (4 * volume.real (Metric.ball (0 : E) r) * weakSymmetryEnergy hu L 0 r) +
        4 * ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) *
          t ^ (-(d : ℝ)) *
          Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) := by
    have hplus := le_abs_self (regularizedDirichletEnergy hu b 3 -
      regularizedDirichletEnergy hu (t • b) (3 * r / 4))
    have hminus := le_abs_self (-(regularizedDirichletEnergy hu b 2 -
      regularizedDirichletEnergy hu (t • b) (r / 2)))
    rw [abs_neg] at hminus
    rw [Real.norm_eq_abs] at hmove2 hmove3
    nlinarith only [hsmall, hplus, hminus, hmove2, hmove3]
  have houter : Metric.ball b 3 ⊆ Metric.ball (0 : E) 4 := by
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith
  have hrho := h.radial_average_le_regularizedDirichletEnergy_sub hd measurableSet_ball
    Metric.isBounded_ball b (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) houter
  apply hrho.trans
  apply mul_le_mul_of_nonneg_left hlarge
  apply div_nonneg hd'.le
  apply mul_nonneg
  · apply mul_nonneg (by norm_num)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num)
      (neg_nonpos.mpr hd'.le))
  · exact measureReal_nonneg

private theorem weakSymmetryEnergy_le_of_radial_on_plane_centers
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : E) 4))
    (L : Submodule ℝ E) {ρ : ℝ}
    (hrad : ∀ b ∈ L, ‖b‖ ≤ 1 / 2 →
      (⨍ y in Metric.ball b 2, ‖weakDifferential hu y (y - b)‖ ^ 2) ≤ ρ) :
    weakSymmetryEnergy hu L 0 1 ≤ (48 * (d : ℝ) + 2) * (2 : ℝ) ^ d * ρ := by
  have hball : Metric.ball (0 : E) 1 ⊆ Metric.ball 0 4 :=
    Metric.ball_subset_ball (by norm_num)
  have hsmall (b : E) (hbmem : b ∈ L) (hb : ‖b‖ ≤ 1 / 2) :
      (⨍ y in Metric.ball (0 : E) 1, ‖weakDifferential hu y (y - b)‖ ^ 2) ≤
        (2 : ℝ) ^ d * ρ := by
    have hcontain : Metric.ball (0 : E) 1 ⊆ Metric.ball b 2 := by
      apply Metric.ball_subset_ball'
      rw [dist_comm, dist_zero_right]
      linarith
    have houter : Metric.ball b 2 ⊆ Metric.ball (0 : E) 4 := by
      apply Metric.ball_subset_ball'
      rw [dist_zero_right]
      linarith
    have hi := ((memLp_weakDifferential_apply_sub hu Metric.isBounded_ball b).mono_measure
      (Measure.restrict_mono houter le_rfl)).norm.integrable_sq
    have hh := average_ball_le_mul_average_ball_of_subset volume 0 b
      (by norm_num : (0 : ℝ) < 1) hcontain hi (Eventually.of_forall fun y => sq_nonneg _)
    simp only [div_one, finrank_euclideanSpace_fin] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hrad b hbmem hb) (by positivity))
  have hbase := hsmall 0 L.zero_mem (by simp)
  have hρ0 : 0 ≤ ρ := (average_nonneg fun y => sq_nonneg
    ‖weakDifferential hu y (y - (0 : E))‖).trans (hrad 0 (L.zero_mem) (by simp))
  let basis := stdOrthonormalBasis ℝ L
  have hdir (i : Fin (Module.finrank ℝ L)) :
      (⨍ y in Metric.ball (0 : E) 1,
        ‖weakDifferential hu y (basis i : E)‖ ^ 2) ≤ 16 * (2 : ℝ) ^ d * ρ := by
    let b : E := (1 / 2 : ℝ) • (basis i : E)
    have hbn : ‖b‖ ≤ 1 / 2 := by
      change ‖(1 / 2 : ℝ) • (basis i : E)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have he : ‖(basis i : E)‖ = 1 := basis.orthonormal.norm_eq_one i
      rw [he]
      norm_num
    have hbmem : b ∈ L := L.smul_mem _ (basis i).property
    have hc := hsmall b hbmem hbn
    have hradint (c : E) : IntegrableOn (fun y =>
        ‖weakDifferential hu y (y - c)‖ ^ 2) (Metric.ball 0 1) :=
      ((memLp_weakDifferential_apply_sub hu Metric.isBounded_ball c).mono_measure
        (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
    have hdint := ((memLp_weakDifferential_apply hu (basis i : E)).mono_measure
      (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
    have ha := average_add ((hradint 0).const_mul 8) ((hradint b).const_mul 8)
    simp only [Pi.add_apply, average_const_mul] at ha
    have hd : (⨍ y in Metric.ball (0 : E) 1,
        ‖weakDifferential hu y (basis i : E)‖ ^ 2) ≤
        8 * (⨍ y in Metric.ball (0 : E) 1, ‖weakDifferential hu y (y - 0)‖ ^ 2) +
        8 * (⨍ y in Metric.ball (0 : E) 1, ‖weakDifferential hu y (y - b)‖ ^ 2) := by
      rw [← ha]
      apply average_mono_ae hdint (((hradint 0).const_mul 8).add ((hradint b).const_mul 8))
      apply Eventually.of_forall
      intro y
      change ‖weakDifferential hu y (basis i : E)‖ ^ 2 ≤
        8 * ‖weakDifferential hu y (y - 0)‖ ^ 2 +
          8 * ‖weakDifferential hu y (y - b)‖ ^ 2
      have hv : (basis i : E) = (2 : ℝ) • ((y - 0) - (y - b)) := by
        dsimp only [b]
        module
      rw [hv, map_smul, map_sub, norm_smul, Real.norm_ofNat, mul_pow]
      nlinarith only [norm_sub_sq_real (weakDifferential hu y (y - 0))
        (weakDifferential hu y (y - b)), norm_add_sq_real (weakDifferential hu y (y - 0))
        (weakDifferential hu y (y - b)),
        sq_nonneg ‖weakDifferential hu y (y - 0) + weakDifferential hu y (y - b)‖]
    linarith
  have ht : (⨍ y in Metric.ball (0 : E) 1, weakTangentialEnergyDensity hu L y) ≤
      16 * (d : ℝ) * (2 : ℝ) ^ d * ρ := by
    simp_rw [weakTangentialEnergyDensity_eq_sum hu L basis]
    have hi (i : Fin (Module.finrank ℝ L)) :=
      ((memLp_weakDifferential_apply hu (basis i : E)).mono_measure
        (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
    have hs := average_finsetSum (s := Finset.univ) (fun i _ => hi i)
    simp only [Finset.sum_apply] at hs
    rw [hs]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdir i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hdim : (Module.finrank ℝ L : ℝ) ≤ d := by
      exact_mod_cast (show Module.finrank ℝ L ≤ d by
        simpa only [finrank_euclideanSpace_fin] using L.finrank_le)
    have hmul := mul_le_mul_of_nonneg_right hdim
      (show 0 ≤ 16 * (2 : ℝ) ^ d * ρ by positivity)
    nlinarith only [hsum, hmul]
  have hs := weakSymmetryEnergy_le_tangential_add_radial hu L 0 hball
  norm_num only [one_pow, mul_one] at hs
  nlinarith only [hs, ht, hbase]

private theorem upward_radial_coefficient_identity (d : ℕ) (hd : 0 < d)
    {r V : ℝ} (hr : 0 < r) (hV : 0 < V) (S Q Z : ℝ) :
    ((d : ℝ) / (4 * ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) *
      ((2 : ℝ) ^ d * V))) *
      ((4 / (d : ℝ) * ((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ)))) *
          (4 * (r ^ d * V) * S) +
        4 * Q * (r / 4) ^ (-(d : ℝ)) * (((4 : ℝ) ^ d * V) * Z)) =
      4 * (2 : ℝ) ^ d * S +
        ((d : ℝ) * Q * (16 : ℝ) ^ d /
          (((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) * (2 : ℝ) ^ d)) *
          r ^ (-(d : ℝ)) * Z := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    rw [← mul_pow]
    norm_num
  have h16 : (16 : ℝ) ^ d = (4 : ℝ) ^ d * (4 : ℝ) ^ d := by
    rw [← mul_pow]
    norm_num
  have hp (x : ℝ) (hx : 0 < x) : x ^ (-(d : ℝ)) = (x ^ d)⁻¹ := by
    rw [Real.rpow_neg hx.le, Real.rpow_natCast]
  have hwindow :
      ((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ))) * r ^ d =
        (4 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) := by
    rw [hp (r / 2) (by positivity), hp (3 * r / 4) (by positivity),
      hp 2 (by norm_num), hp 3 (by norm_num)]
    simp only [div_pow, mul_pow]
    simp only [h4]
    field_simp [hr.ne', pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0),
      pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
  have hshrink : (r / 4) ^ (-(d : ℝ)) = (4 : ℝ) ^ d * r ^ (-(d : ℝ)) := by
    rw [Real.div_rpow hr.le (by norm_num), hp 4 (by norm_num), div_inv_eq_mul]
    ring
  have hinner :
      (4 / (d : ℝ) * ((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ)))) *
          (4 * (r ^ d * V) * S) =
        (16 / (d : ℝ)) * (4 : ℝ) ^ d *
          ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) * V * S := by
    calc
      _ = (16 / (d : ℝ)) *
          (((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ))) * r ^ d) * V * S :=
        by ring
      _ = _ := by rw [hwindow]; ring
  simp only [hinner, hshrink, h16, h4]
  field_simp [hD.ne', hd'.ne', hV.ne',
    pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
  ring

private theorem sqrt_energy_integrals_eq_volume_mul_averages
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : E) 4)) :
    Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) =
      volume.real (Metric.ball (0 : E) 4) *
        (Real.sqrt (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2)) := by
  have hE := measure_smul_setAverage (μ := (volume : Measure E))
    (weakEnergyDensity hu) (s := Metric.ball 0 4) (measure_ball_lt_top (μ := volume)).ne
  have hK := measure_smul_setAverage (μ := (volume : Measure E))
    (fun y => ‖weakDifferential hu y y‖ ^ 2) (s := Metric.ball 0 4)
    (measure_ball_lt_top (μ := volume)).ne
  rw [smul_eq_mul] at hE hK
  rw [← hE, ← hK]
  rw [Real.sqrt_mul (measureReal_nonneg : 0 ≤ volume.real (Metric.ball (0 : E) 4)),
    Real.sqrt_mul (measureReal_nonneg : 0 ≤ volume.real (Metric.ball (0 : E) 4))]
  calc
    _ = (Real.sqrt (volume.real (Metric.ball (0 : E) 4)) *
          Real.sqrt (volume.real (Metric.ball (0 : E) 4))) *
        (Real.sqrt (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt measureReal_nonneg]

private theorem IsDomainStationary.weakSymmetryEnergy_unit_le_of_smaller_scale
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : E) 4)}
    (h : IsDomainStationary hu) (hd : 0 < d) (L : Submodule ℝ E)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    weakSymmetryEnergy hu L 0 1 ≤
      ((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d) * weakSymmetryEnergy hu L 0 r +
        ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
          ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
          ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
          r ^ (-(d : ℝ)) *
          Real.sqrt (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) := by
  let V := volume.real (Metric.ball (0 : E) 1)
  let S := weakSymmetryEnergy hu L 0 r
  let Q := (2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))
  let D := (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))
  let Eavg := ⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y
  let Kavg := ⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2
  let Z := Real.sqrt Eavg * Real.sqrt Kavg
  let ρ := 4 * (2 : ℝ) ^ d * S +
    ((d : ℝ) * Q * (16 : ℝ) ^ d / (D * (2 : ℝ) ^ d)) * r ^ (-(d : ℝ)) * Z
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hvol (a : E) {s : ℝ} (hs : 0 < s) :
      volume.real (Metric.ball a s) = s ^ d * V := by
    simp only [V, measureReal_def, Measure.addHaar_ball_of_pos volume a hs,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hs.le d)]
  have hroot :
      Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) =
      ((4 : ℝ) ^ d * V) * Z := by
    rw [sqrt_energy_integrals_eq_volume_mul_averages hu, hvol 0 (by norm_num)]
  have hrad : ∀ b ∈ L, ‖b‖ ≤ 1 / 2 →
      (⨍ y in Metric.ball b 2, ‖weakDifferential hu y (y - b)‖ ^ 2) ≤ ρ := by
    intro b hb hbn
    apply (h.radial_average_le_small_symmetry_and_radial hd L hr hr1 b hb hbn).trans_eq
    rw [hvol b (by norm_num), hvol 0 hr]
    calc
      _ = ((d : ℝ) / (4 * D * ((2 : ℝ) ^ d * V))) *
          ((4 / (d : ℝ) * ((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ)))) *
              (4 * (r ^ d * V) * S) +
            4 * Q * (r / 4) ^ (-(d : ℝ)) *
              (Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
                Real.sqrt (∫ y in Metric.ball (0 : E) 4,
                  ‖weakDifferential hu y y‖ ^ 2))) := by dsimp only [D, Q, S]; ring
      _ = ((d : ℝ) / (4 * D * ((2 : ℝ) ^ d * V))) *
          ((4 / (d : ℝ) * ((r / 2) ^ (-(d : ℝ)) - (3 * r / 4) ^ (-(d : ℝ)))) *
              (4 * (r ^ d * V) * S) +
            4 * Q * (r / 4) ^ (-(d : ℝ)) * (((4 : ℝ) ^ d * V) * Z)) := by
        rw [hroot]
      _ = ρ := upward_radial_coefficient_identity d hd hr hV S Q Z
  have hh := weakSymmetryEnergy_le_of_radial_on_plane_centers hu L hrad
  apply hh.trans_eq
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    rw [← mul_pow]
    norm_num
  dsimp only [ρ, S, Q, D, Z, Eavg, Kavg]
  rw [h4]
  field_simp [hD.ne', pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Upward transfer preserves the actual input plane. The error is the product
of the normalized total and radial energy on the admissible fourfold ball. -/
theorem IsDomainStationary.weakSymmetryEnergy_le_of_smaller_scale
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (L : Submodule ℝ E) (a : E)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1)
    (hball : Metric.ball a (4 * R) ⊆ Ω) :
    weakSymmetryEnergy hu L a R ≤
      ((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d) * weakSymmetryEnergy hu L a (R * r) +
        ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
          ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
          ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
          r ^ (-(d : ℝ)) *
          Real.sqrt (R ^ 2 * ⨍ y in Metric.ball a (4 * R), weakEnergyDensity hu y) *
          Real.sqrt (⨍ y in Metric.ball a (4 * R),
            ‖weakDifferential hu y (y - a)‖ ^ 2) := by
  let Ω' := (fun y : E => a + R • y) ⁻¹' Ω
  let hu' := fun j => (hu j).compAddSmul a hR.ne'
  have hpre : (fun y : E => a + R • y) ⁻¹' Metric.ball a (4 * R) = Metric.ball 0 4 := by
    simpa only [smul_zero, add_zero, mul_comm R (4 : ℝ)] using
      Metric.preimage_add_smul_ball a 0 hR 4
  have hball' : Metric.ball (0 : E) 4 ⊆ Ω' := by
    rw [← hpre]
    exact preimage_mono hball
  let hv := fun j => MemW1pWitness.restrict Metric.isOpen_ball hball' (hu' j)
  have hΩ' : MeasurableSet Ω' := hΩ.preimage (by fun_prop)
  have hvstation : IsDomainStationary hv :=
    (h.compAddSmul a hR.ne').restrict hΩ' Metric.isOpen_ball hball'
  have hh := hvstation.weakSymmetryEnergy_unit_le_of_smaller_scale hd L hr hr1
  have hscore (s : ℝ) : weakSymmetryEnergy hv L 0 s =
      weakSymmetryEnergy hu L a (R * s) := by
    change weakSymmetryEnergy hu' L 0 s = _
    simpa only [smul_zero, add_zero] using weakSymmetryEnergy_compAddSmul hu L a 0 hR s
  have henergy : (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hv y) =
      R ^ 2 * ⨍ y in Metric.ball a (4 * R), weakEnergyDensity hu y := by
    change (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu' y) = _
    dsimp only [hu']
    simp_rw [weakEnergyDensity_compAddSmul]
    rw [average_const_mul, ← hpre]
    rw [setAverage_comp_add_smul volume (weakEnergyDensity hu) a hR.ne']
  have hradial : (⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hv y y‖ ^ 2) =
      ⨍ y in Metric.ball a (4 * R), ‖weakDifferential hu y (y - a)‖ ^ 2 := by
    have hpoint (y : E) : ‖weakDifferential hv y y‖ ^ 2 =
        ‖weakDifferential hu (a + R • y) ((a + R • y) - a)‖ ^ 2 := by
      change ‖weakDifferential hu' y y‖ ^ 2 = _
      simp only [hu', weakDifferential_compAddSmul, smul_apply, add_sub_cancel_left,
        map_smul]
    simp_rw [hpoint]
    rw [← hpre]
    exact setAverage_comp_add_smul volume
      (fun y => ‖weakDifferential hu y (y - a)‖ ^ 2) a hR.ne' _
  rw [hscore 1, hscore r, henergy, hradial] at hh
  simpa only [mul_one] using hh


private theorem IsDomainStationary.radial_average_le_large_symmetry_and_radial
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : E) 4)}
    (h : IsDomainStationary hu) (hd : 0 < d) (L : Submodule ℝ E)
    {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (b : E)
    (hb : b ∈ L) (hbn : ‖b‖ ≤ 1 / 2) :
    (⨍ y in Metric.ball (r • b) (2 * r),
      ‖weakDifferential hu y (y - r • b)‖ ^ 2) ≤
      ((d : ℝ) / (4 * ((2 * r) ^ (-(d : ℝ)) - (3 * r) ^ (-(d : ℝ))) *
        volume.real (Metric.ball (r • b) (2 * r)))) *
      ((4 / (d : ℝ) * ((1 / 2 : ℝ) ^ (-(d : ℝ)) - (3 / 4 : ℝ) ^ (-(d : ℝ)))) *
          (4 * volume.real (Metric.ball (0 : E) 1) * weakSymmetryEnergy hu L 0 1) +
        4 * ((1 / 2 : ℝ) ^ (1 - (d : ℝ)) + (3 / 4 : ℝ) ^ (1 - (d : ℝ))) *
          (4 * r) ^ (-(d : ℝ)) *
          Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2)) := by
  let t := 4 * r
  let a : E := (1 / 4 : ℝ) • b
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have han : ‖a‖ ≤ 1 / 8 := by
    dsimp only [a]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hta : t • a = r • b := by dsimp only [t, a]; module
  have hsmallBall : Metric.ball a (3 / 4) ⊆ Metric.ball (0 : E) 4 := by
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith
  have hI := radial_integral_le_four_mul_symmetry hu L (by norm_num : (0 : ℝ) < 1)
    a (L.smul_mem _ hb) (by simpa only [one_div] using han)
    (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4))
  norm_num only [mul_one] at hI
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hcoeff : 0 ≤ 4 / (d : ℝ) *
      ((1 / 2 : ℝ) ^ (-(d : ℝ)) - (3 / 4 : ℝ) ^ (-(d : ℝ))) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num)
      (neg_nonpos.mpr hd'.le))
  have hdrop := h.regularizedDirichletEnergy_sub_le_radial_energy hd
    measurableSet_ball Metric.isBounded_ball a (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) hsmallBall
  have hsmall := hdrop.trans (mul_le_mul_of_nonneg_left hI hcoeff)
  have hmove (q : ℝ) (hq : 0 < q) (hq3 : q ≤ 3 / 4) :
      ‖regularizedDirichletEnergy hu a q -
        regularizedDirichletEnergy hu (r • b) (t * q)‖ ≤
      4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) := by
    have hwindow : Metric.closedBall (0 : E) (‖a - 0‖ + q) ⊆ Metric.ball 0 4 := by
      apply Metric.closedBall_subset_ball
      rw [sub_zero]
      linarith
    have hh := h.norm_regularizedDirichletEnergy_sub_contract_center_le
      Metric.isOpen_ball Metric.isBounded_ball 0 a hq ht ht1 hwindow
    simp only [sub_zero, zero_add, hta] at hh
    apply hh.trans
    have hfactor : 0 ≤ 4 * q ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) :=
      by positivity
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) ht.le) hfactor
  have hmove2 := hmove (1 / 2) (by norm_num) (by norm_num)
  have hmove3 := hmove (3 / 4) (by norm_num) (by norm_num)
  have ht2 : t * (1 / 2) = 2 * r := by dsimp only [t]; ring
  have ht3 : t * (3 / 4) = 3 * r := by dsimp only [t]; ring
  rw [ht2, Real.norm_eq_abs] at hmove2
  rw [ht3, Real.norm_eq_abs] at hmove3
  have hlarge : regularizedDirichletEnergy hu (r • b) (3 * r) -
      regularizedDirichletEnergy hu (r • b) (2 * r) ≤
      (4 / (d : ℝ) * ((1 / 2 : ℝ) ^ (-(d : ℝ)) - (3 / 4 : ℝ) ^ (-(d : ℝ)))) *
          (4 * volume.real (Metric.ball (0 : E) 1) * weakSymmetryEnergy hu L 0 1) +
        4 * ((1 / 2 : ℝ) ^ (1 - (d : ℝ)) + (3 / 4 : ℝ) ^ (1 - (d : ℝ))) *
          t ^ (-(d : ℝ)) *
          Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) := by
    have hplus := le_abs_self (-(regularizedDirichletEnergy hu a (3 / 4) -
      regularizedDirichletEnergy hu (r • b) (3 * r)))
    have hminus := le_abs_self (regularizedDirichletEnergy hu a (1 / 2) -
      regularizedDirichletEnergy hu (r • b) (2 * r))
    rw [abs_neg] at hplus
    nlinarith only [hsmall, hplus, hminus, hmove2, hmove3]
  have houter : Metric.ball (r • b) (3 * r) ⊆ Metric.ball (0 : E) 4 := by
    apply Metric.ball_subset_ball'
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    have hb' := mul_le_mul_of_nonneg_left hbn hr.le
    linarith
  have hrho := h.radial_average_le_regularizedDirichletEnergy_sub hd measurableSet_ball
    Metric.isBounded_ball (r • b) (by positivity : 0 < 2 * r)
    (by linarith : 2 * r < 3 * r) houter
  apply hrho.trans
  apply mul_le_mul_of_nonneg_left hlarge
  apply div_nonneg hd'.le
  apply mul_nonneg
  · apply mul_nonneg (by norm_num)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (neg_nonpos.mpr hd'.le))
  · exact measureReal_nonneg

private theorem downward_radial_coefficient_identity (d : ℕ) (hd : 0 < d)
    {r V : ℝ} (hr : 0 < r) (hV : 0 < V) (S Q Z : ℝ) :
    ((d : ℝ) / (4 * ((2 * r) ^ (-(d : ℝ)) - (3 * r) ^ (-(d : ℝ))) *
      ((2 * r) ^ d * V))) *
      ((4 / (d : ℝ) * ((1 / 2 : ℝ) ^ (-(d : ℝ)) - (3 / 4 : ℝ) ^ (-(d : ℝ)))) *
          (4 * V * S) +
        4 * Q * (4 * r) ^ (-(d : ℝ)) * (((4 : ℝ) ^ d * V) * Z)) =
      4 * (2 : ℝ) ^ d * S +
        ((d : ℝ) * Q /
          (((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) * (2 : ℝ) ^ d)) *
          r ^ (-(d : ℝ)) * Z := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    rw [← mul_pow]
    norm_num
  have hp (x : ℝ) (hx : 0 < x) : x ^ (-(d : ℝ)) = (x ^ d)⁻¹ := by
    rw [Real.rpow_neg hx.le, Real.rpow_natCast]
  have hden :
      4 * ((2 * r) ^ (-(d : ℝ)) - (3 * r) ^ (-(d : ℝ))) * ((2 * r) ^ d * V) =
        4 * ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) * ((2 : ℝ) ^ d * V) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le, hp r hr, mul_pow]
    field_simp [hr.ne']
  have hwindow :
      ((1 / 2 : ℝ) ^ (-(d : ℝ)) - (3 / 4 : ℝ) ^ (-(d : ℝ))) =
        (4 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) := by
    rw [hp (1 / 2) (by norm_num), hp (3 / 4) (by norm_num),
      hp 2 (by norm_num), hp 3 (by norm_num)]
    simp only [div_pow, one_pow, h4]
    field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0),
      pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
  have hshrink : (4 * r) ^ (-(d : ℝ)) * (4 : ℝ) ^ d = r ^ (-(d : ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le, hp 4 (by norm_num)]
    field_simp
  rw [hden, hwindow]
  have herror : 4 * Q * (4 * r) ^ (-(d : ℝ)) * (((4 : ℝ) ^ d * V) * Z) =
      4 * Q * r ^ (-(d : ℝ)) * V * Z := by
    calc
      _ = 4 * Q * ((4 * r) ^ (-(d : ℝ)) * (4 : ℝ) ^ d) * V * Z := by ring
      _ = _ := by rw [hshrink]
  rw [herror, h4]
  field_simp [hD.ne', hd'.ne', hV.ne',
    pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]

private theorem radial_average_compAddSmul
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (a b : E) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    (⨍ y in Metric.ball b s,
      ‖weakDifferential (fun j => (hu j).compAddSmul a hR.ne') y (y - b)‖ ^ 2) =
      ⨍ y in Metric.ball (a + R • b) (R * s),
        ‖weakDifferential hu y (y - (a + R • b))‖ ^ 2 := by
  have hpoint (y : E) :
      ‖weakDifferential (fun j => (hu j).compAddSmul a hR.ne') y (y - b)‖ ^ 2 =
        ‖weakDifferential hu (a + R • y) ((a + R • y) - (a + R • b))‖ ^ 2 := by
    simp only [weakDifferential_compAddSmul, smul_apply, add_sub_add_left_eq_sub,
      ← smul_sub, map_smul]
  simp_rw [hpoint]
  rw [← Metric.preimage_add_smul_ball a b hR s]
  exact setAverage_comp_add_smul volume
    (fun y => ‖weakDifferential hu y (y - (a + R • b))‖ ^ 2) a hR.ne' _

private theorem weakSymmetryEnergy_le_of_radial_on_scaled_plane_centers
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : E) 4))
    (L : Submodule ℝ E) {r ρ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrad : ∀ b ∈ L, ‖b‖ ≤ 1 / 2 →
      (⨍ y in Metric.ball (r • b) (2 * r),
        ‖weakDifferential hu y (y - r • b)‖ ^ 2) ≤ ρ) :
    weakSymmetryEnergy hu L 0 r ≤ (48 * (d : ℝ) + 2) * (2 : ℝ) ^ d * ρ := by
  let hu' := fun j => (hu j).compAddSmul 0 hr.ne'
  have hball : Metric.ball (0 : E) 4 ⊆
      (fun y : E => (0 : E) + r • y) ⁻¹' Metric.ball 0 4 := by
    intro y hy
    simp only [mem_preimage, zero_add, Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_of_nonneg hr.le]
    have hn : ‖y‖ < 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact (mul_le_mul_of_nonneg_right hr1 (norm_nonneg y)).trans_lt
      (by simpa only [one_mul] using hn)
  let hv := fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu' j)
  have hradv : ∀ b ∈ L, ‖b‖ ≤ 1 / 2 →
      (⨍ y in Metric.ball b 2, ‖weakDifferential hv y (y - b)‖ ^ 2) ≤ ρ := by
    intro b hb hbn
    dsimp only [hv]
    rw [weakDifferential_restrict]
    dsimp only [hu']
    rw [radial_average_compAddSmul hu 0 b hr 2]
    simpa only [zero_add, mul_comm r (2 : ℝ)] using hrad b hb hbn
  have hh := weakSymmetryEnergy_le_of_radial_on_plane_centers hv L hradv
  have hscore := weakSymmetryEnergy_compAddSmul hu L 0 0 hr 1
  simp only [smul_zero, zero_add, mul_one] at hscore
  have hrestrict := weakSymmetryEnergy_restrict hu' Metric.isOpen_ball hball L 0 1
  rw [hrestrict, hscore] at hh
  exact hh

private theorem downward_error_coefficient_le_upward (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (48 * (d : ℝ) + 2) *
        ((1 / 2 : ℝ) ^ (1 - (d : ℝ)) + (3 / 4 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) ≤
      (d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  have hp (x : ℝ) (hx : 0 < x) : x ^ (1 - (d : ℝ)) = x / x ^ d := by
    rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_natCast]
  have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    rw [← mul_pow]
    norm_num
  have hQ : (1 / 2 : ℝ) ^ (1 - (d : ℝ)) + (3 / 4 : ℝ) ^ (1 - (d : ℝ)) =
      ((4 : ℝ) ^ d / 4) *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) := by
    rw [hp (1 / 2) (by norm_num), hp (3 / 4) (by norm_num),
      hp 2 (by norm_num), hp 3 (by norm_num)]
    simp only [div_pow, one_pow, h4]
    field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0),
      pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
    ring
  rw [hQ]
  have hc : (4 : ℝ) ^ d / 4 ≤ (16 : ℝ) ^ d := by
    have hp4 : 0 ≤ (4 : ℝ) ^ d := by positivity
    have h416 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num : (4 : ℝ) ≤ 16) d
    linarith
  apply (div_le_div_iff_of_pos_right hD).mpr
  have hq : 0 ≤ (2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ)) := by positivity
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hq)
    (show 0 ≤ (d : ℝ) * (48 * (d : ℝ) + 2) by positivity)
  simpa only [mul_assoc] using hm

private theorem IsDomainStationary.weakSymmetryEnergy_small_scale_le_unit
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : E) 4)}
    (h : IsDomainStationary hu) (hd : 0 < d) (L : Submodule ℝ E)
    {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) :
    weakSymmetryEnergy hu L 0 r ≤
      ((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d) * weakSymmetryEnergy hu L 0 1 +
        ((d : ℝ) * (48 * (d : ℝ) + 2) *
          ((1 / 2 : ℝ) ^ (1 - (d : ℝ)) + (3 / 4 : ℝ) ^ (1 - (d : ℝ))) /
          ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
          r ^ (-(d : ℝ)) *
          Real.sqrt (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) := by
  let V := volume.real (Metric.ball (0 : E) 1)
  let D := (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ))
  let Q := (1 / 2 : ℝ) ^ (1 - (d : ℝ)) + (3 / 4 : ℝ) ^ (1 - (d : ℝ))
  let S := weakSymmetryEnergy hu L 0 1
  let Z := Real.sqrt (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
    Real.sqrt (⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2)
  let ρ := 4 * (2 : ℝ) ^ d * S +
    ((d : ℝ) * Q / (D * (2 : ℝ) ^ d)) * r ^ (-(d : ℝ)) * Z
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hvol (b : E) {s : ℝ} (hs : 0 < s) :
      volume.real (Metric.ball b s) = s ^ d * V := by
    simp only [V, measureReal_def, Measure.addHaar_ball_of_pos volume b hs,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hs.le d)]
  have hroot : Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) =
      ((4 : ℝ) ^ d * V) * Z := by
    rw [sqrt_energy_integrals_eq_volume_mul_averages hu, hvol 0 (by norm_num)]
  have hrad : ∀ b ∈ L, ‖b‖ ≤ 1 / 2 →
      (⨍ y in Metric.ball (r • b) (2 * r),
        ‖weakDifferential hu y (y - r • b)‖ ^ 2) ≤ ρ := by
    intro b hb hbn
    apply (h.radial_average_le_large_symmetry_and_radial hd L hr hr4 b hb hbn).trans_eq
    rw [hvol (r • b) (by positivity), hvol 0 (by norm_num : (0 : ℝ) < 1)]
    norm_num only [one_pow, one_mul]
    calc
      _ = ((d : ℝ) / (4 * ((2 * r) ^ (-(d : ℝ)) - (3 * r) ^ (-(d : ℝ))) *
          ((2 * r) ^ d * V))) *
          ((4 / (d : ℝ) *
              ((1 / 2 : ℝ) ^ (-(d : ℝ)) - (3 / 4 : ℝ) ^ (-(d : ℝ)))) *
              (4 * V * S) + 4 * Q * (4 * r) ^ (-(d : ℝ)) *
            (Real.sqrt (∫ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
              Real.sqrt (∫ y in Metric.ball (0 : E) 4,
                ‖weakDifferential hu y y‖ ^ 2))) := by dsimp only [Q, S]; ring
      _ = ((d : ℝ) / (4 * ((2 * r) ^ (-(d : ℝ)) - (3 * r) ^ (-(d : ℝ))) *
          ((2 * r) ^ d * V))) *
          ((4 / (d : ℝ) *
              ((1 / 2 : ℝ) ^ (-(d : ℝ)) - (3 / 4 : ℝ) ^ (-(d : ℝ)))) *
              (4 * V * S) + 4 * Q * (4 * r) ^ (-(d : ℝ)) *
            (((4 : ℝ) ^ d * V) * Z)) := by rw [hroot]
      _ = ρ := downward_radial_coefficient_identity d hd hr hV S Q Z
  have hh := weakSymmetryEnergy_le_of_radial_on_scaled_plane_centers hu L hr
    (by linarith : r ≤ 1) hrad
  apply hh.trans_eq
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    rw [← mul_pow]
    norm_num
  dsimp only [ρ, S, Q, D, Z]
  rw [h4]
  field_simp [hD.ne', pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
  ring

private theorem IsDomainStationary.weakSymmetryEnergy_unit_le_of_larger_scale
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : E) 4)}
    (h : IsDomainStationary hu) (hd : 0 < d) (L : Submodule ℝ E)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    weakSymmetryEnergy hu L 0 r ≤
      ((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d) * weakSymmetryEnergy hu L 0 1 +
        ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
          ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
          ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
          r ^ (-(d : ℝ)) *
          Real.sqrt (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu y) *
          Real.sqrt (⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hu y y‖ ^ 2) := by
  by_cases hr4 : r ≤ 1 / 4
  · apply (h.weakSymmetryEnergy_small_scale_le_unit hd L hr hr4).trans
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (downward_error_coefficient_le_upward d hd)
          (Real.rpow_nonneg hr.le _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · have hrestrict := weakSymmetryEnergy_le_scale_ratio hu L (0 : E) hr hr1
      (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4))
    have hratio : 1 / r ≤ 4 := (div_le_iff₀ hr).mpr (by linarith)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / r) hratio d
    have hscore := weakSymmetryEnergy_nonneg hu L 0 1
    have hfirst : (1 / r) ^ d * weakSymmetryEnergy hu L 0 1 ≤
        ((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d) * weakSymmetryEnergy hu L 0 1 := by
      apply mul_le_mul_of_nonneg_right _ hscore
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hp4 : 0 ≤ (4 : ℝ) ^ d := by positivity
      nlinarith only [hpow, hd0, hp4]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hD : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
        (neg_neg_of_pos hd'))
    exact (hrestrict.trans hfirst).trans (le_add_of_nonneg_right (by positivity))

/-- Downward transfer preserves the actual input plane. The error is the product
of the normalized total and radial energy on the admissible fourfold ball. -/
theorem IsDomainStationary.weakSymmetryEnergy_le_of_larger_scale
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (L : Submodule ℝ E) (a : E)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1)
    (hball : Metric.ball a (4 * R) ⊆ Ω) :
    weakSymmetryEnergy hu L a (R * r) ≤
      ((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d) * weakSymmetryEnergy hu L a R +
        ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
          ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
          ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
          r ^ (-(d : ℝ)) *
          Real.sqrt (R ^ 2 * ⨍ y in Metric.ball a (4 * R), weakEnergyDensity hu y) *
          Real.sqrt (⨍ y in Metric.ball a (4 * R),
            ‖weakDifferential hu y (y - a)‖ ^ 2) := by
  let Ω' := (fun y : E => a + R • y) ⁻¹' Ω
  let hu' := fun j => (hu j).compAddSmul a hR.ne'
  have hpre : (fun y : E => a + R • y) ⁻¹' Metric.ball a (4 * R) = Metric.ball 0 4 := by
    simpa only [smul_zero, add_zero, mul_comm R (4 : ℝ)] using
      Metric.preimage_add_smul_ball a 0 hR 4
  have hball' : Metric.ball (0 : E) 4 ⊆ Ω' := by
    rw [← hpre]
    exact preimage_mono hball
  let hv := fun j => MemW1pWitness.restrict Metric.isOpen_ball hball' (hu' j)
  have hΩ' : MeasurableSet Ω' := hΩ.preimage (by fun_prop)
  have hvstation : IsDomainStationary hv :=
    (h.compAddSmul a hR.ne').restrict hΩ' Metric.isOpen_ball hball'
  have hh := hvstation.weakSymmetryEnergy_unit_le_of_larger_scale hd L hr hr1
  have hscore (s : ℝ) : weakSymmetryEnergy hv L 0 s =
      weakSymmetryEnergy hu L a (R * s) := by
    change weakSymmetryEnergy hu' L 0 s = _
    simpa only [smul_zero, add_zero] using weakSymmetryEnergy_compAddSmul hu L a 0 hR s
  have henergy : (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hv y) =
      R ^ 2 * ⨍ y in Metric.ball a (4 * R), weakEnergyDensity hu y := by
    change (⨍ y in Metric.ball (0 : E) 4, weakEnergyDensity hu' y) = _
    dsimp only [hu']
    simp_rw [weakEnergyDensity_compAddSmul]
    rw [average_const_mul, ← hpre]
    rw [setAverage_comp_add_smul volume (weakEnergyDensity hu) a hR.ne']
  have hradial : (⨍ y in Metric.ball (0 : E) 4, ‖weakDifferential hv y y‖ ^ 2) =
      ⨍ y in Metric.ball a (4 * R), ‖weakDifferential hu y (y - a)‖ ^ 2 := by
    have hpoint (y : E) : ‖weakDifferential hv y y‖ ^ 2 =
        ‖weakDifferential hu (a + R • y) ((a + R • y) - a)‖ ^ 2 := by
      change ‖weakDifferential hu' y y‖ ^ 2 = _
      simp only [hu', weakDifferential_compAddSmul, smul_apply, add_sub_cancel_left,
        map_smul]
    simp_rw [hpoint]
    rw [← hpre]
    exact setAverage_comp_add_smul volume
      (fun y => ‖weakDifferential hu y (y - a)‖ ^ 2) a hR.ne' _
  rw [hscore 1, hscore r, henergy, hradial] at hh
  simpa only [mul_one] using hh


private theorem symmetry_transfer_error_le
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (hd : 0 < d) (a : E) {R r Λ δ ε : ℝ} (hr : 0 < r)
    (henergy : R ^ 2 * (⨍ y in Metric.ball a (4 * R), weakEnergyDensity hu y) ≤ Λ)
    (hzero : IsQuantitativelySymmetric hu 0 δ a (4 * R))
    (hbudget :
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
        r ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt δ ≤ ε) :
    ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
      ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
      ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
      r ^ (-(d : ℝ)) *
      Real.sqrt (R ^ 2 * (⨍ y in Metric.ball a (4 * R), weakEnergyDensity hu y)) *
      Real.sqrt (⨍ y in Metric.ball a (4 * R),
        ‖weakDifferential hu y (y - a)‖ ^ 2) ≤ ε := by
  have hrad := ((isQuantitativelySymmetric_zero_iff hu δ a (4 * R)).mp hzero).2.2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  apply le_trans _ hbudget
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy)
    positivity
  · exact Real.sqrt_le_sqrt hrad.le
  · exact Real.sqrt_nonneg _
  · positivity

/-- Under an explicit radial-error budget, symmetry at the smaller ball transfers
upward using the same actual witness plane. -/
theorem IsDomainStationary.isQuantitativelySymmetric_of_smaller_scale
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (a : E)
    {R r Λ δ ε : ℝ} {k : ℕ} (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1)
    (henergy : R ^ 2 * (⨍ y in Metric.ball a (4 * R), weakEnergyDensity hu y) ≤ Λ)
    (hzero : IsQuantitativelySymmetric hu 0 δ a (4 * R))
    (hsmall : IsQuantitativelySymmetric hu k ε a (R * r))
    (hbudget :
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
        r ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt δ ≤ ε) :
    IsQuantitativelySymmetric hu k (((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * ε) a R := by
  obtain ⟨_, _, L, hL, hscore⟩ := hsmall
  have hh := h.weakSymmetryEnergy_le_of_smaller_scale hd hΩ L a hR hr hr1 hzero.2.1
  have he := symmetry_transfer_error_le hu hd a hr henergy hzero hbudget
  have hA : 0 < (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d := by positivity
  have hstrict := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hscore hA) he
  refine ⟨hR, (Metric.ball_subset_ball (by linarith : R ≤ 4 * R)).trans hzero.2.1,
    L, hL, ?_⟩
  exact (hh.trans_lt hstrict).trans_eq (by ring)

/-- Under the same explicit radial-error budget, symmetry at the larger ball
transfers downward using the same actual witness plane. -/
theorem IsDomainStationary.isQuantitativelySymmetric_of_larger_scale
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (a : E)
    {R r Λ δ ε : ℝ} {k : ℕ} (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1)
    (henergy : R ^ 2 * (⨍ y in Metric.ball a (4 * R), weakEnergyDensity hu y) ≤ Λ)
    (hzero : IsQuantitativelySymmetric hu 0 δ a (4 * R))
    (hlarge : IsQuantitativelySymmetric hu k ε a R)
    (hbudget :
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
        r ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt δ ≤ ε) :
    IsQuantitativelySymmetric hu k (((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * ε)
      a (R * r) := by
  obtain ⟨_, _, L, hL, hscore⟩ := hlarge
  have hh := h.weakSymmetryEnergy_le_of_larger_scale hd hΩ L a hR hr hr1 hzero.2.1
  have he := symmetry_transfer_error_le hu hd a hr henergy hzero hbudget
  have hA : 0 < (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d := by positivity
  have hstrict := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hscore hA) he
  have hrr : R * r ≤ 4 * R :=
    (mul_le_mul_of_nonneg_left hr1 hR.le).trans (by linarith)
  refine ⟨mul_pos hR hr, (Metric.ball_subset_ball hrr).trans hzero.2.1, L, hL, ?_⟩
  exact (hh.trans_lt hstrict).trans_eq (by ring)

end DeGiorgi

namespace DeGiorgi

private theorem symmetry_transfer_threshold_mem_Icc
    (d : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (δ : ℝ) :
    min 1 ((C * Real.sqrt δ / ε) ^ (1 / (d : ℝ))) ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_min (by norm_num) (Real.rpow_nonneg (by positivity) _), min_le_left _ _⟩

private theorem symmetry_transfer_threshold_tendsto_zero
    (d : ℕ) (hd : 0 < d) (C ε : ℝ) :
    Tendsto (fun δ : ℝ => min 1 ((C * Real.sqrt δ / ε) ^ (1 / (d : ℝ))))
      (𝓝 0) (𝓝 0) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd'
  have hc : Continuous (fun δ : ℝ =>
      min 1 ((C * Real.sqrt δ / ε) ^ (1 / (d : ℝ)))) := by
    apply continuous_const.min
    exact (Real.continuous_rpow_const hp.le).comp
      ((continuous_const.mul Real.continuous_sqrt).div_const ε)
  simpa only [Real.sqrt_zero, mul_zero, zero_div, Real.zero_rpow hp.ne',
    min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using hc.tendsto 0

private theorem symmetry_transfer_threshold_eq_one_or_budget
    (d : ℕ) (hd : 0 < d) {C ε δ r : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hthreshold : min 1 ((C * Real.sqrt δ / ε) ^ (1 / (d : ℝ))) ≤ r) :
    r = 1 ∨ C * r ^ (-(d : ℝ)) * Real.sqrt δ ≤ ε := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx : 0 ≤ C * Real.sqrt δ / ε := by positivity
  by_cases hlarge : 1 ≤ (C * Real.sqrt δ / ε) ^ (1 / (d : ℝ))
  · left
    rw [min_eq_left hlarge] at hthreshold
    exact le_antisymm hr1 hthreshold
  · right
    rw [min_eq_right (lt_of_not_ge hlarge).le] at hthreshold
    have hbase : C * Real.sqrt δ / ε ≤ r ^ (d : ℝ) :=
      (Real.rpow_inv_le_iff_of_pos hx hr.le hd').mp
        (by simpa only [one_div] using hthreshold)
    have hm := (div_le_iff₀ hε).mp hbase
    rw [Real.rpow_neg hr.le]
    calc
      C * (r ^ (d : ℝ))⁻¹ * Real.sqrt δ =
          (C * Real.sqrt δ) / r ^ (d : ℝ) := by ring
      _ ≤ ε := (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mpr
        (by simpa only [mul_comm] using hm)

variable {d n : ℕ}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- An explicit radius threshold tends to zero with the radial-symmetry
 tolerance. Above it, symmetry transfers in both directions with the same
 plane. The threshold depends only on dimension, energy and the input tolerance. -/
theorem IsDomainStationary.exists_symmetry_transfer_scale
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4)}
    (h : IsDomainStationary hu) (hd : 0 < d) {Λ ε : ℝ} (hε : 0 < ε)
    (henergy :
      (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, weakEnergyDensity hu y) ≤ Λ) :
    let B := (d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
      ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
      ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))
    ∃ ω : ℝ → ℝ,
      (∀ δ, ω δ = min 1 ((B * Real.sqrt Λ * Real.sqrt δ / ε) ^ (1 / (d : ℝ)))) ∧
      (∀ δ, ω δ ∈ Icc (0 : ℝ) 1) ∧
      Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ δ, IsQuantitativelySymmetric hu 0 δ 0 4 →
        ∀ r, 0 < r → r ≤ 1 → ω δ ≤ r →
          ∀ k,
            (IsQuantitativelySymmetric hu k ε 0 1 →
              IsQuantitativelySymmetric hu k (((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * ε)
                0 r) ∧
            (IsQuantitativelySymmetric hu k ε 0 r →
              IsQuantitativelySymmetric hu k (((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * ε)
                0 1) := by
  dsimp only
  let B := (d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
    ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
    ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))
  let C := B * Real.sqrt Λ
  let ω : ℝ → ℝ := fun δ => min 1 ((C * Real.sqrt δ / ε) ^ (1 / (d : ℝ)))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := mul_nonneg hB (Real.sqrt_nonneg _)
  have hA : 0 < (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d := by positivity
  have htol : ε < ((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * ε := by
    nlinarith only [mul_pos hA hε]
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · intro δ
    rfl
  · exact symmetry_transfer_threshold_mem_Icc d hC hε
  · exact symmetry_transfer_threshold_tendsto_zero d hd C ε
  · intro δ hzero r hr hr1 hω k
    rcases symmetry_transfer_threshold_eq_one_or_budget d hd hC hε hr hr1 hω with
      hunit | hbudget
    · subst r
      constructor <;> intro hsym <;> rcases hsym with ⟨hpos, hball, L, hL, hscore⟩
      · exact ⟨hpos, hball, L, hL, hscore.trans htol⟩
      · exact ⟨hpos, hball, L, hL, hscore.trans htol⟩
    · have hbudget' : B * r ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt δ ≤ ε := by
        calc
          _ = C * r ^ (-(d : ℝ)) * Real.sqrt δ := by dsimp only [C]; ring
          _ ≤ ε := hbudget
      have henergy' : (1 : ℝ) ^ 2 *
          (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (4 * 1),
            weakEnergyDensity hu y) ≤ Λ := by
        simpa only [one_pow, one_mul, mul_one] using henergy
      have hzero' : IsQuantitativelySymmetric hu 0 δ 0 (4 * 1) := by
        simpa only [mul_one] using hzero
      constructor
      · intro hsym
        have hh := h.isQuantitativelySymmetric_of_larger_scale hd measurableSet_ball 0
          (by norm_num : (0 : ℝ) < 1) hr hr1 henergy' hzero' hsym hbudget'
        simpa only [one_mul] using hh
      · intro hsym
        have hh := h.isQuantitativelySymmetric_of_smaller_scale hd measurableSet_ball 0
          (by norm_num : (0 : ℝ) < 1) hr hr1 henergy' hzero'
          (by simpa only [one_mul] using hsym) hbudget'
        simpa only [one_mul] using hh

end DeGiorgi
