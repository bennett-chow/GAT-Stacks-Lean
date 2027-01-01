/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.SpatialEnergyCenter
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy
import HarmonicMaps.Analysis.Calculus.QuadraticBallCutoff

import HarmonicMaps.Analysis.Sobolev.ScaledWeakEnergy

/-!
# Spatial comparison of regularized Dirichlet energy

Chow--Jiang--Naber, Chapter9, `l:annular_decomp:Step1`, working book v46.
The radius-one-half quadratic profile has compact support strictly inside
B1. Its exact scaling identity permits the stationary spatial-energy estimate
at twice the desired energy radius, with the actual segment containment.

The canonical-prefix center-transfer lemmas correspond to working v88,
Chapter9, `l:annular_decomp:canonical_prefix_harmonic`.
-/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Exact conversion of the spatial quadratic cutoff to regularized energy. -/
theorem regularizedDirichletEnergy_dilate_eq_quadratic_spatialEnergy
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (a b : E) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    regularizedDirichletEnergy hu (a + t • b) (t * q) =
      q ^ (2 - (d : ℝ)) *
        spatialWeightedDirichletEnergy hu (quadraticBallCutoff b q) a t := by
  unfold regularizedDirichletEnergy weightedDirichletEnergy spatialWeightedDirichletEnergy
  have hpoint (y : E) :
      max (1 - 2 * (‖y - (a + t • b)‖ ^ 2 / (2 * (t * q) ^ 2))) 0 =
        quadraticBallCutoff b q (t⁻¹ • (y - a)) := by
    unfold quadraticBallCutoff
    congr 1
    have hv : t⁻¹ • (y - a) - b = t⁻¹ • (y - (a + t • b)) := by
      simp only [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne',
        one_smul]
    rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    field_simp [ht.ne', hq.ne']
  simp_rw [hpoint]
  rw [Real.mul_rpow ht.le hq.le]
  ring

/-- Translation comparison of regularized energy. Radius twice the energy
radius provides the true compact-support margin needed by the spatial identity. -/
theorem IsDomainStationary.norm_regularizedDirichletEnergy_sub_center_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (a b : E) {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1,
      Metric.ball (a + t • (b - a)) (2 * r) ⊆ Ω) :
    ‖regularizedDirichletEnergy hu b r - regularizedDirichletEnergy hu a r‖ ≤
      4 / r * Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω,
          ‖weakDifferential hu y (b - a)‖ ^ 2) := by
  let φ : E → ℝ := quadraticBallCutoff 0 (1 / 2)
  have hφ : LipschitzWith 4 φ := by
    have hC : (4 : ℝ≥0) = ⟨(2 : ℝ) / (1 / 2), by norm_num⟩ := by
      apply Subtype.ext
      change (4 : ℝ) = 2 / (1 / 2)
      norm_num
    rw [hC]
    exact lipschitzWith_quadraticBallCutoff (0 : E)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hs : tsupport φ ⊆ Metric.closedBall 0 (1 / 2) :=
    tsupport_quadraticBallCutoff_subset_closedBall 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall (0 : E) (1 / 2)).of_isClosed_subset (isClosed_tsupport _) hs
  have hs1 : tsupport φ ⊆ Metric.ball 0 1 :=
    hs.trans (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  have hg : ∀ᵐ y ∂volume, ‖gradient φ y‖ ≤ 4 :=
    Eventually.of_forall fun y => by
      unfold gradient
      rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
      exact norm_fderiv_le_of_lipschitz ℝ hφ
  have he (x : E) : regularizedDirichletEnergy hu x r =
      (1 / 2 : ℝ) ^ (2 - (d : ℝ)) * spatialWeightedDirichletEnergy hu φ x (2 * r) := by
    have hid : (2 * r) * (1 / 2 : ℝ) = r := by ring
    simpa only [smul_zero, add_zero, hid] using
      regularizedDirichletEnergy_dilate_eq_quadratic_spatialEnergy hu x 0
        (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < 2 * r)
  have hh := h.norm_spatialWeightedDirichletEnergy_sub_le hΩ hΩb hφ hc hs1 hg
    a b (by positivity : 0 < 2 * r) hballs
  rw [he a, he b, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
  have hm := mul_le_mul_of_nonneg_left hh
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 - (d : ℝ)))
  apply hm.trans_eq
  have hp : (2 * r) ^ (2 - (d : ℝ)) =
      2 ^ (2 - (d : ℝ)) * r ^ (2 - (d : ℝ)) := Real.mul_rpow (by norm_num) hr.le
  have hroot (A : ℝ) : Real.sqrt ((2 * r) ^ (2 - (d : ℝ)) * A) =
      Real.sqrt (2 ^ (2 - (d : ℝ))) * Real.sqrt (r ^ (2 - (d : ℝ)) * A) := by
    rw [hp, mul_assoc, Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _)]
  simp only [hroot]
  have hsq := Real.mul_self_sqrt (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (2 - (d : ℝ)))
  have hinv : (1 / 2 : ℝ) ^ (2 - (d : ℝ)) * 2 ^ (2 - (d : ℝ)) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  calc
    _ = ((1 / 2 : ℝ) ^ (2 - (d : ℝ)) *
        (Real.sqrt (2 ^ (2 - (d : ℝ))) * Real.sqrt (2 ^ (2 - (d : ℝ))))) *
        (4 / r * Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω,
          ‖weakDifferential hu y (b - a)‖ ^ 2)) := by ring
    _ = _ := by rw [hsq, hinv, one_mul]

/-- Local moving-center transport using the energy on the containing ball. -/
theorem IsDomainStationary.norm_regularizedDirichletEnergy_sub_center_le_local
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (a w : E) {r R : ℝ} (hr : 0 < r)
    (hR : Metric.ball a R ⊆ Ω) (hmargin : ‖w‖ + 2 * r ≤ R) :
    ‖regularizedDirichletEnergy hu (a + w) r - regularizedDirichletEnergy hu a r‖ ≤
      4 / r * Real.sqrt (r ^ (2 - (d : ℝ)) *
        ∫ y in Metric.ball a R, weakEnergyDensity hu y) *
      Real.sqrt (r ^ (2 - (d : ℝ)) *
        ∫ y in Metric.ball a R, ‖weakDifferential hu y w‖ ^ 2) := by
  let hv := fun j => MemW1pWitness.restrict Metric.isOpen_ball hR (hu j)
  have hs : IsDomainStationary hv := h.restrict hΩ Metric.isOpen_ball hR
  have hballs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Metric.ball (a + t • ((a + w) - a)) (2 * r) ⊆ Metric.ball a R := by
    apply Metric.ball_subset_ball'
    rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith only [hmargin, mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)]
  have hb0 : Metric.ball a r ⊆ Metric.ball a R := Metric.ball_subset_ball (by
    nlinarith only [hmargin, norm_nonneg w, hr])
  have hb1 : Metric.ball (a + w) r ⊆ Metric.ball a R := by
    apply Metric.ball_subset_ball'
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith only [hmargin, hr]
  have hh := hs.norm_regularizedDirichletEnergy_sub_center_le
    Metric.isOpen_ball Metric.isBounded_ball a (a + w) hr hballs
  rw [regularizedDirichletEnergy_restrict hΩ Metric.isOpen_ball hR hu (a + w) hr hb1,
    regularizedDirichletEnergy_restrict hΩ Metric.isOpen_ball hR hu a hr hb0] at hh
  simpa only [hv, weakEnergyDensity_restrict, weakDifferential_restrict,
    add_sub_cancel_left] using hh


/-- The actual regularized energy is globally Lipschitz in its center at each
positive radius. This uses the total source energy and does not require
stationarity or containment of the tested ball in the source. -/
theorem lipschitzWith_regularizedDirichletEnergy_center
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (2 * r ^ (1 - (d : ℝ)) *
      ∫ y in Ω, weakEnergyDensity hu y)) (fun x => regularizedDirichletEnergy hu x r) := by
  have hφ : LipschitzWith 2 (quadraticBallCutoff (0 : E) 1) := by
    have hC : (2 : ℝ≥0) = ⟨(2 : ℝ) / 1, by norm_num⟩ := by
      apply Subtype.ext
      norm_num
    rw [hC]
    exact lipschitzWith_quadraticBallCutoff (0 : E) (by norm_num : (0 : ℝ) < 1)
  have he (x : E) : regularizedDirichletEnergy hu x r =
      spatialWeightedDirichletEnergy hu (quadraticBallCutoff (0 : E) 1) x r := by
    simpa only [smul_zero, add_zero, mul_one, Real.one_rpow, one_mul] using
      regularizedDirichletEnergy_dilate_eq_quadratic_spatialEnergy hu x 0
        (by norm_num : (0 : ℝ) < 1) hr
  have hp : r ^ (2 - (d : ℝ)) / r = r ^ (1 - (d : ℝ)) := by
    calc
      _ = r ^ (2 - (d : ℝ)) / r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((2 - (d : ℝ)) - 1) := (Real.rpow_sub hr _ _).symm
      _ = _ := by congr 1; ring
  have hh := lipschitzWith_spatialWeightedDirichletEnergy_center hu hΩ hΩb hφ hr
  simpa only [← he, hp, NNReal.coe_ofNat, mul_comm (r ^ (1 - (d : ℝ))) 2] using hh


open Metric

private theorem IsDomainStationary.scaled_energy_double_ball_le_total
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (x : E) {q Λ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hball : ball x 2 ⊆ Ω) (henergy : (∫ z in Ω, weakEnergyDensity hu z) ≤ Λ) :
    q ^ (2 - (d : ℝ)) * (∫ z in ball x (2 * q), weakEnergyDensity hu z) ≤ Λ := by
  have hm := h.monotoneOn_scaledDirichletEnergy hΩ x hball
    (show 2 * q ∈ Ioc (0 : ℝ) 2 by constructor <;> linarith)
    (show (2 : ℝ) ∈ Ioc (0 : ℝ) 2 by constructor <;> norm_num)
    (by linarith : 2 * q ≤ 2)
  have hi := setIntegral_mono_set (integrable_weakEnergyDensity hu)
    (Eventually.of_forall (weakEnergyDensity_nonneg hu)) (Eventually.of_forall hball)
  have hp : 0 < (2 : ℝ) ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hh := hm.trans (mul_le_mul_of_nonneg_left (hi.trans henergy) hp.le)
  change (2 * q) ^ (2 - (d : ℝ)) *
    (∫ z in ball x (2 * q), weakEnergyDensity hu z) ≤
      (2 : ℝ) ^ (2 - (d : ℝ)) * Λ at hh
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq.le, mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ hp).mp hh

/-- A scale-uniform center error follows by restricting the actual witness
to B_(2q)(x) before applying the existing center Lipschitz theorem.
The source contains B2(x); both radius-q energy balls are retained. -/
theorem IsDomainStationary.norm_regularizedDirichletEnergy_sub_near_center_le
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) {x y : E} {q Λ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hdist : dist y x ≤ q) (hball : ball x 2 ⊆ Ω)
    (henergy : (∫ z in Ω, weakEnergyDensity hu z) ≤ Λ) :
    ‖regularizedDirichletEnergy hu y q - regularizedDirichletEnergy hu x q‖ ≤
      2 * Λ * (dist y x / q) := by
  have hsub : ball x (2 * q) ⊆ Ω :=
    (ball_subset_ball (by linarith : 2 * q ≤ 2)).trans hball
  let hv := fun j => MemW1pWitness.restrict isOpen_ball hsub (hu j)
  have hLip := lipschitzWith_regularizedDirichletEnergy_center hv
    measurableSet_ball isBounded_ball hq
  have hh := hLip.dist_le_mul y x
  have hE0 : 0 ≤ ∫ z in ball x (2 * q), weakEnergyDensity hu z :=
    integral_nonneg (weakEnergyDensity_nonneg hu)
  have hyq : ball y q ⊆ ball x (2 * q) := by
    apply ball_subset_ball'
    linarith only [hdist]
  have hxq : ball x q ⊆ ball x (2 * q) := ball_subset_ball (by linarith)
  have heqy := regularizedDirichletEnergy_restrict hΩ isOpen_ball hsub hu y hq hyq
  have heqx := regularizedDirichletEnergy_restrict hΩ isOpen_ball hsub hu x hq hxq
  change dist (regularizedDirichletEnergy hv y q) (regularizedDirichletEnergy hv x q) ≤
    _ at hh
  rw [heqy, heqx] at hh
  simp only [hv, weakEnergyDensity_restrict, Real.dist_eq,
    Real.coe_toNNReal _ (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hq.le _)) hE0)] at hh
  have hscaled := h.scaled_energy_double_ball_le_total hΩ x hq hq1 hball henergy
  have hpow : q ^ (1 - (d : ℝ)) = q ^ (2 - (d : ℝ)) / q := by
    calc
      _ = q ^ ((2 - (d : ℝ)) - 1) := by congr 1; ring
      _ = q ^ (2 - (d : ℝ)) / q ^ (1 : ℝ) := Real.rpow_sub hq _ _
      _ = _ := by rw [Real.rpow_one]
  have hcoef : 2 * q ^ (1 - (d : ℝ)) *
      (∫ z in ball x (2 * q), weakEnergyDensity hu z) ≤ 2 * Λ / q := by
    rw [hpow]
    have hm := mul_le_mul_of_nonneg_left hscaled (by positivity : (0 : ℝ) ≤ 2 / q)
    convert hm using 1 <;> ring
  rw [Real.norm_eq_abs]
  exact hh.trans ((mul_le_mul_of_nonneg_right hcoef dist_nonneg).trans_eq (by ring))

/-- Original-carrier pinching at a positive query transports to the nearby
prefix center. The large-radius comparison uses the original whole source;
the small-radius comparison uses the retained local source from the prior lemma. -/
theorem IsDomainStationary.regularizedDirichletEnergy_drop_near_center_le
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {x y : E} {q Λ κ ζ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hκ1 : κ ≤ 1)
    (hdist : dist y x ≤ κ * q) (hball : ball x 8 ⊆ Ω)
    (henergy : (∫ z in Ω, weakEnergyDensity hu z) ≤ Λ)
    (hpinch : regularizedDirichletEnergy hu x 8 -
      regularizedDirichletEnergy hu x q ≤ ζ) :
    regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ≤
      ζ + (2 + 2 * (2 : ℝ) ^ (1 - (d : ℝ))) * Λ * κ := by
  have hE0 : 0 ≤ ∫ z in Ω, weakEnergyDensity hu z :=
    integral_nonneg (weakEnergyDensity_nonneg hu)
  have hΛ : 0 ≤ Λ := hE0.trans henergy
  have hκ : 0 ≤ κ := by
    have hmul : 0 ≤ κ * q := dist_nonneg.trans hdist
    nlinarith only [hmul, hq]
  have heq : dist y x ≤ q := hdist.trans (by nlinarith only [hκ1, hq])
  have heκ : dist y x ≤ κ := hdist.trans (by nlinarith only [hκ, hq1])
  have hlocal := h.norm_regularizedDirichletEnergy_sub_near_center_le hΩ hq hq1 heq
    ((ball_subset_ball (by norm_num : (2 : ℝ) ≤ 8)).trans hball) henergy
  have hratio : dist y x / q ≤ κ := (div_le_iff₀ hq).mpr hdist
  have hlocal' : regularizedDirichletEnergy hu x q - regularizedDirichletEnergy hu y q ≤
      2 * Λ * κ := by
    have hh := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * Λ)
    rw [Real.norm_eq_abs] at hlocal
    linarith only [hlocal, hh,
      neg_le_abs (regularizedDirichletEnergy hu y q - regularizedDirichletEnergy hu x q)]
  have hLip := lipschitzWith_regularizedDirichletEnergy_center hu hΩ hΩb
    (by norm_num : (0 : ℝ) < 2)
  have houter := hLip.dist_le_mul y x
  have hC0 : 0 ≤ 2 * (2 : ℝ) ^ (1 - (d : ℝ)) := by positivity
  simp only [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hC0 hE0)] at houter
  have houter' : regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu x 2 ≤
      (2 * (2 : ℝ) ^ (1 - (d : ℝ))) * Λ * κ := by
    apply (le_abs_self _).trans (houter.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left henergy hC0)
      heκ dist_nonneg (mul_nonneg hC0 hΛ)
  have hmono := h.monotoneOn_regularizedDirichletEnergy hΩ hΩb x hball
    (show (2 : ℝ) ∈ Ioc (0 : ℝ) 8 by constructor <;> norm_num)
    (show (8 : ℝ) ∈ Ioc (0 : ℝ) 8 by constructor <;> norm_num)
    (by norm_num : (2 : ℝ) ≤ 8)
  nlinarith only [hlocal', houter', hmono, hpinch]


end DeGiorgi
