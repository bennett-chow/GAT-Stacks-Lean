/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.Analysis.HilbertSchmidt.OrthogonalExtension
import HarmonicMaps.Analysis.InnerProductSpace.ProjectionGap
import Mathlib.Analysis.SpecialFunctions.Sqrt

import HarmonicMaps.Geometry.AffineNormalShift

/-!
Actual weak-map symmetry on containing balls controls
angles and affine offsets on a common ball with no extra symmetry direction.
The common-ball energy mechanics are private; public hypotheses retain actual
chosen symmetry scores.
These estimates supply the analytic comparisons needed for the Chapter9
annular subspace family; they do not construct that family by themselves.
The enlarged-plane comparison keeps the outer score and local radial average
separate. Source: Chapter4, `thm: quant dim reduct 4.21`, V112 working book.
-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

private theorem norm_sub_add_sq_le_three_commonBall
    {F : Type*} [NormedAddCommGroup F] (u v w : F) :
    ‖u - v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have ht : ‖u - v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u - v) w).trans (add_le_add (norm_sub_le u v) le_rfl)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [hsq, sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖),
    sq_nonneg (‖v‖ - ‖w‖)]

private theorem finrank_orthogonal_adjoin_commonBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Submodule ℝ E) {v : E}
    (hvP : v ∈ Pᗮ) (hv : v ≠ 0) :
    Module.finrank ℝ ↥(P ⊔ Submodule.span ℝ ({v} : Set E)) =
      Module.finrank ℝ P + 1 := by
  apply Submodule.finrank_sup_span_singleton
  intro hv'
  exact hv (inner_self_eq_zero.mp
    (Submodule.inner_left_of_mem_orthogonal hv' hvP))

namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem average_orthogonal_extension_commonBall
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) {v z : E} {r : ℝ} (hvP : v ∈ Pᗮ)
    (hball : Metric.ball z r ⊆ Ω) :
    (⨍ y in Metric.ball z r,
      weakTangentialEnergyDensity hu (P ⊔ Submodule.span ℝ ({v} : Set E)) y) * ‖v‖ ^ 2 =
      (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y) * ‖v‖ ^ 2 +
      (⨍ y in Metric.ball z r, ‖weakDifferential hu y v‖ ^ 2) := by
  have hTi := (integrable_weakTangentialEnergyDensity hu P).mono_set hball
  have hJi : IntegrableOn (fun y => ‖weakDifferential hu y v‖ ^ 2)
      (Metric.ball z r) :=
    ((memLp_weakDifferential_apply hu v).mono_measure
      (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
  have he : (fun y => weakTangentialEnergyDensity hu
      (P ⊔ Submodule.span ℝ ({v} : Set E)) y * ‖v‖ ^ 2) =
      fun y => weakTangentialEnergyDensity hu P y * ‖v‖ ^ 2 +
        ‖weakDifferential hu y v‖ ^ 2 := by
    funext y
    exact (weakDifferential hu y).hilbertSchmidtInner_sup_span_singleton_mul_norm_sq P hvP
  have he' := congrArg (fun f : E → ℝ => ⨍ y in Metric.ball z r, f y) he
  have hadd := average_add (hTi.mul_const (‖v‖ ^ 2)) hJi
  simp only [Pi.add_apply, average_mul_const] at hadd he'
  exact he'.trans hadd

/- Restrict the original nonnegative score, retaining both the tangential
coefficient and its actual affine radial field. -/
private theorem symmetry_components_on_contained_ball
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) {a z : E} {r R δ : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hball : Metric.ball a R ⊆ Ω)
    (hcontain : Metric.ball z r ⊆ Metric.ball a R)
    (hscore : weakSymmetryEnergy hu P a R < δ) :
    r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y) ≤
        (R / r) ^ d * δ ∧
      (⨍ y in Metric.ball z r,
        ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2) ≤ (R / r) ^ d * δ := by
  let I : E → ℝ := fun y => R ^ 2 * weakTangentialEnergyDensity hu P y +
    ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2
  let T : ℝ := ⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y
  let G : ℝ := ⨍ y in Metric.ball z r, I y
  have hunit := hcontain.trans hball
  have hTi := (integrable_weakTangentialEnergyDensity hu P).mono_set hunit
  have hRi : IntegrableOn (fun y => ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2)
      (Metric.ball a R) :=
    (memLp_weakDifferential_apply_linear_sub_on_ball
      hu a hball Pᗮ.starProjection).norm.integrable_sq
  have hi : IntegrableOn I (Metric.ball a R) :=
    (((integrable_weakTangentialEnergyDensity hu P).mono_set hball).const_mul _).add hRi
  have hi0 : 0 ≤ᵐ[volume.restrict (Metric.ball a R)] I :=
    Eventually.of_forall fun y => add_nonneg
      (mul_nonneg (sq_nonneg R) (weakTangentialEnergyDensity_nonneg hu P y)) (sq_nonneg _)
  have hG : G ≤ (R / r) ^ d * δ := by
    have hcomp := average_ball_le_mul_average_ball_of_subset volume z a hr hcontain hi hi0
    have hid : (⨍ y in Metric.ball a R, I y) = weakSymmetryEnergy hu P a R := rfl
    rw [finrank_euclideanSpace_fin, hid] at hcomp
    exact hcomp.trans (mul_le_mul_of_nonneg_left hscore.le
      (pow_nonneg (div_nonneg (hr.trans_le hrR).le hr.le) d))
  have hT : R ^ 2 * T ≤ G := by
    rw [show R ^ 2 * T = ⨍ y in Metric.ball z r,
      R ^ 2 * weakTangentialEnergyDensity hu P y by rw [average_const_mul]]
    exact average_mono_ae (hTi.const_mul _) (hi.mono_set hcontain)
      (Eventually.of_forall fun y => le_add_of_nonneg_right (sq_nonneg _))
  have hT0 : 0 ≤ T := average_nonneg (weakTangentialEnergyDensity_nonneg hu P)
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.le hrR 2) hT0).trans (hT.trans hG)
  · apply (average_mono_ae (hRi.mono_set hcontain) (hi.mono_set hcontain)
      (Eventually.of_forall fun y => le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg R) (weakTangentialEnergyDensity_nonneg hu P y)))).trans hG

private theorem normal_component_sq_le_of_common_ball_energy
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P Q : Submodule ℝ E) {k : ℕ} (hP : Module.finrank ℝ P = k)
    {z : E} {r δ ε η : ℝ}
    (hlocal : IsQuantitativelySymmetric hu k δ z r)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε z r)
    (hδη : δ ≤ η)
    (hTP : r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y) ≤ η)
    (hTQ : r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu Q y) ≤ η)
    {v : E} (hv : v ∈ Q) :
    ε * ‖Pᗮ.starProjection v‖ ^ 2 ≤ 19 * η * ‖v‖ ^ 2 := by
  classical
  let w := Pᗮ.starProjection v
  let ρ : ℝ := ‖w‖ ^ 2
  let ν : ℝ := ‖v‖ ^ 2
  have hη : 0 ≤ η := hlocal.tolerance_pos.le.trans hδη
  have hρ : 0 ≤ ρ := sq_nonneg _
  have hν : 0 ≤ ν := sq_nonneg _
  have hρν : ρ ≤ ν := pow_le_pow_left₀ (norm_nonneg _)
    (Pᗮ.norm_starProjection_apply_le v) 2
  by_cases hw : w = 0
  · change ε * ‖w‖ ^ 2 ≤ 19 * η * ν
    simp only [hw, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  let L := P ⊔ Submodule.span ℝ ({w} : Set E)
  have hwP : w ∈ Pᗮ := Pᗮ.starProjection_apply_mem v
  have hL : Module.finrank ℝ L = k + 1 := by
    simpa only [L, hP] using finrank_orthogonal_adjoin_commonBall P hwP hw
  let TP : ℝ := ⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y
  let TQ : ℝ := ⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu Q y
  let TL : ℝ := ⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu L y
  let H : ℝ := ⨍ y in Metric.ball z r, ‖weakDifferential hu y (y - z)‖ ^ 2
  let J : ℝ := ⨍ y in Metric.ball z r, ‖weakDifferential hu y w‖ ^ 2
  have hPi := (integrable_weakTangentialEnergyDensity hu P).mono_set hlocal.2.1
  have hQi := (integrable_weakTangentialEnergyDensity hu Q).mono_set hlocal.2.1
  have hJi : IntegrableOn (fun y => ‖weakDifferential hu y w‖ ^ 2) (Metric.ball z r) :=
    ((memLp_weakDifferential_apply hu w).mono_measure
      (Measure.restrict_mono hlocal.2.1 le_rfl)).norm.integrable_sq
  have hJ : J ≤ 2 * (TQ + TP) * ν := by
    have he : (⨍ y in Metric.ball z r,
        2 * (weakTangentialEnergyDensity hu Q y + weakTangentialEnergyDensity hu P y) * ν) =
        2 * (TQ + TP) * ν := by
      have hh := average_add hQi hPi
      simp only [Pi.add_apply] at hh
      rw [average_mul_const, average_const_mul, hh]
    rw [← he]
    apply average_mono_ae hJi (((hQi.add hPi).const_mul 2).mul_const ν)
    filter_upwards [] with y
    have hh := (weakDifferential hu y).norm_apply_starProjection_orthogonal_sq_le P v
    have hq := norm_weakDifferential_apply_sq_le_tangentialEnergyDensity hu Q y hv
    change ‖weakDifferential hu y w‖ ^ 2 ≤
      2 * (weakTangentialEnergyDensity hu Q y + weakTangentialEnergyDensity hu P y) * ν
    change ‖weakDifferential hu y w‖ ^ 2 ≤
      2 * ‖weakDifferential hu y v‖ ^ 2 + 2 *
        (weakTangentialEnergyDensity hu P y * ν) at hh
    change ‖weakDifferential hu y v‖ ^ 2 ≤ weakTangentialEnergyDensity hu Q y * ν at hq
    nlinarith only [hh, hq]
  have hJr : r ^ 2 * J ≤ 4 * η * ν := by
    have hh := mul_le_mul_of_nonneg_left hJ (sq_nonneg r)
    have hp := mul_le_mul_of_nonneg_right hTP hν
    have hq := mul_le_mul_of_nonneg_right hTQ hν
    change r ^ 2 * TP * ν ≤ η * ν at hp
    change r ^ 2 * TQ * ν ≤ η * ν at hq
    nlinarith only [hh, hp, hq]
  have hH : H ≤ 2 * δ := by
    obtain ⟨S, _, hS⟩ := hlocal.2.2
    exact (radial_average_le_two_mul_weakSymmetryEnergy hu S z hlocal.2.1).trans
      (mul_le_mul_of_nonneg_left hS.le (by norm_num))
  have hLT : TL * ρ = TP * ρ + J :=
    average_orthogonal_extension_commonBall hu P hwP hlocal.2.1
  have hscore : ε ≤ 3 * r ^ 2 * TL + 2 * H :=
    (le_of_not_gt fun hlt => hn ⟨hlocal.1, hlocal.2.1, L, hL, hlt⟩).trans
      (weakSymmetryEnergy_le_tangential_add_radial hu L z hlocal.2.1)
  have hsm := mul_le_mul_of_nonneg_right hscore hρ
  have hTm := mul_le_mul_of_nonneg_right hTP hρ
  change r ^ 2 * TP * ρ ≤ η * ρ at hTm
  have hHm : 2 * H * ρ ≤ 4 * η * ρ := by
    have hh := mul_le_mul_of_nonneg_right hH hρ
    have hd := mul_le_mul_of_nonneg_right hδη hρ
    nlinarith only [hh, hd]
  have hLTm := congrArg (fun t : ℝ => r ^ 2 * t) hLT
  have hρm := mul_le_mul_of_nonneg_left hρν hη
  change ε * ρ ≤ 19 * η * ν
  nlinarith only [hsm, hTm, hHm, hJr, hLTm, hρm]

/-- Chosen symmetry planes on two containing balls have close direction
projections when their common ball has no extra symmetry direction. The exact
volume-ratio loss is retained and no small-error assumption is imposed. -/
theorem norm_starProjection_sub_le_of_symmetry_on_containing_balls
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P Q : Submodule ℝ E) {k : ℕ}
    (hP : Module.finrank ℝ P = k) (hQ : Module.finrank ℝ Q = k)
    {a b z : E} {r R S δ ε : ℝ}
    (hrR : r ≤ R) (hrS : r ≤ S)
    (hballP : Metric.ball a R ⊆ Ω) (hballQ : Metric.ball b S ⊆ Ω)
    (hcontainP : Metric.ball z r ⊆ Metric.ball a R)
    (hcontainQ : Metric.ball z r ⊆ Metric.ball b S)
    (hscoreP : weakSymmetryEnergy hu P a R < δ)
    (hscoreQ : weakSymmetryEnergy hu Q b S < δ)
    (hlocal : IsQuantitativelySymmetric hu k δ z r)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε z r) (hε : 0 < ε) :
    ‖P.starProjection - Q.starProjection‖ ≤
      2 * Real.sqrt (19 * (max ((R / r) ^ d) ((S / r) ^ d) * δ) / ε) := by
  let η := max ((R / r) ^ d) ((S / r) ^ d) * δ
  have hδ : 0 < δ := hlocal.tolerance_pos
  have hp1 : 1 ≤ (R / r) ^ d := one_le_pow₀
    ((le_div_iff₀ hlocal.1).mpr (by simpa only [one_mul] using hrR))
  have hpη : (R / r) ^ d * δ ≤ η :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le
  have hqη : (S / r) ^ d * δ ≤ η :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  have hδη : δ ≤ η := (by nlinarith only [hp1, hδ] : δ ≤ (R / r) ^ d * δ).trans hpη
  have hη : 0 ≤ η := hδ.le.trans hδη
  have hTP := (symmetry_components_on_contained_ball hu P hlocal.1 hrR
    hballP hcontainP hscoreP).1.trans hpη
  have hTQ := (symmetry_components_on_contained_ball hu Q hlocal.1 hrS
    hballQ hcontainQ hscoreQ).1.trans hqη
  have hnormal (P Q : Submodule ℝ E) (hP : Module.finrank ℝ P = k)
      (hTP : r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y) ≤ η)
      (hTQ : r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu Q y) ≤ η)
      (v : E) (hv : v ∈ Q) :
      ‖Pᗮ.starProjection v‖ ≤ Real.sqrt (19 * η / ε) * ‖v‖ := by
    have hs := normal_component_sq_le_of_common_ball_energy hu P Q hP hlocal hn
      hδη hTP hTQ hv
    have hsq : ‖Pᗮ.starProjection v‖ ^ 2 ≤ (19 * η / ε) * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hε).mpr
      nlinarith only [hs]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 19 * η / ε)]
    exact hsq
  have hg := P.norm_starProjection_sub_le_of_normal_bounds Q
    (Real.sqrt_nonneg (19 * η / ε)) (Real.sqrt_nonneg (19 * η / ε))
    (hnormal Q P hQ hTQ hTP) (hnormal P Q hP hTP hTQ)
  simpa only [two_mul] using hg

private theorem normal_center_pointwise_commonBall
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) (a z y : E) {r : ℝ} (hy : ‖y - z‖ ≤ r) :
    ‖weakDifferential hu y (Pᗮ.starProjection (z - a))‖ ^ 2 ≤
      3 * (‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2 +
        ‖weakDifferential hu y (y - z)‖ ^ 2 + r ^ 2 * weakTangentialEnergyDensity hu P y) := by
  have he : Pᗮ.starProjection (z - a) =
      Pᗮ.starProjection (y - a) - (y - z) + P.starProjection (y - z) := by
    simp only [Submodule.starProjection_orthogonal_val, map_sub]
    abel
  have hp := (weakDifferential hu y).norm_apply_starProjection_sq_le P (y - z)
  have hm := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hy 2) (weakTangentialEnergyDensity_nonneg hu P y)
  rw [he, map_add, map_sub]
  have hh := norm_sub_add_sq_le_three_commonBall
    (weakDifferential hu y (Pᗮ.starProjection (y - a)))
    (weakDifferential hu y (y - z)) (weakDifferential hu y (P.starProjection (y - z)))
  change ‖weakDifferential hu y (P.starProjection (y - z))‖ ^ 2 ≤
    weakTangentialEnergyDensity hu P y * ‖y - z‖ ^ 2 at hp
  nlinarith only [hh, hp, hm]

private theorem average_normal_center_le_three_components_commonBall
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) (a z : E) {r : ℝ}
    (hball : Metric.ball z r ⊆ Ω)
    (hRi : IntegrableOn (fun y =>
      ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2) (Metric.ball z r)) :
    (⨍ y in Metric.ball z r,
      ‖weakDifferential hu y (Pᗮ.starProjection (z - a))‖ ^ 2) ≤
      3 * ((⨍ y in Metric.ball z r,
        ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2) +
        (⨍ y in Metric.ball z r, ‖weakDifferential hu y (y - z)‖ ^ 2) +
        r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y)) := by
  have hTi := (integrable_weakTangentialEnergyDensity hu P).mono_set hball
  have hHi : IntegrableOn (fun y => ‖weakDifferential hu y (y - z)‖ ^ 2)
      (Metric.ball z r) := by
    simpa only [ContinuousLinearMap.id_apply] using!
      (memLp_weakDifferential_apply_linear_sub_on_ball hu z hball
        (ContinuousLinearMap.id ℝ E)).norm.integrable_sq
  have hJi : IntegrableOn (fun y =>
      ‖weakDifferential hu y (Pᗮ.starProjection (z - a))‖ ^ 2) (Metric.ball z r) :=
    ((memLp_weakDifferential_apply hu (Pᗮ.starProjection (z - a))).mono_measure
      (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
  have he : (⨍ y in Metric.ball z r,
      ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2 +
        ‖weakDifferential hu y (y - z)‖ ^ 2 + r ^ 2 * weakTangentialEnergyDensity hu P y) =
      (⨍ y in Metric.ball z r,
        ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2) +
        (⨍ y in Metric.ball z r, ‖weakDifferential hu y (y - z)‖ ^ 2) +
        r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y) := by
    have hadd := average_add (hRi.add hHi) (hTi.const_mul (r ^ 2))
    have hfirst := average_add hRi hHi
    simp only [Pi.add_apply, average_const_mul] at hadd hfirst
    rw [hfirst] at hadd
    exact hadd
  rw [← he, ← average_const_mul]
  apply average_mono_ae hJi (((hRi.add hHi).add (hTi.const_mul _)).const_mul 3)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
  exact normal_center_pointwise_commonBall hu P a z y
    (show ‖y - z‖ ≤ r from
      (show ‖y - z‖ < r by simpa only [Metric.mem_ball, dist_eq_norm] using hy).le)

/-- Enlarge the actual chosen plane by the normal displacement of the new center.
The containing-ball score and the local radial average remain independent inputs.
No stationarity or nonsymmetry premise is needed for this score comparison. -/
theorem weakSymmetryEnergy_orthogonal_extension_mul_norm_sq_le
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) {a z : E} {r R δ : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hball : Metric.ball a R ⊆ Ω)
    (hcontain : Metric.ball z r ⊆ Metric.ball a R)
    (hscore : weakSymmetryEnergy hu P a R < δ) :
    let v := Pᗮ.starProjection (z - a)
    weakSymmetryEnergy hu (P ⊔ Submodule.span ℝ ({v} : Set E)) z r * ‖v‖ ^ 2 ≤
      (3 * ‖v‖ ^ 2 + 18 * r ^ 2) * ((R / r) ^ d * δ) +
        (2 * ‖v‖ ^ 2 + 9 * r ^ 2) *
          (⨍ y in Metric.ball z r, ‖weakDifferential hu y (y - z)‖ ^ 2) := by
  dsimp only
  let v := Pᗮ.starProjection (z - a)
  let Q := P ⊔ Submodule.span ℝ ({v} : Set E)
  let T := ⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y
  let TQ := ⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu Q y
  let A := ⨍ y in Metric.ball z r,
    ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2
  let H := ⨍ y in Metric.ball z r, ‖weakDifferential hu y (y - z)‖ ^ 2
  let J := ⨍ y in Metric.ball z r, ‖weakDifferential hu y v‖ ^ 2
  let D := (R / r) ^ d * δ
  have hinner := hcontain.trans hball
  obtain ⟨hT, hA⟩ :=
    symmetry_components_on_contained_ball hu P hr hrR hball hcontain hscore
  change r ^ 2 * T ≤ D at hT
  change A ≤ D at hA
  have hRi : IntegrableOn (fun y =>
      ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2) (Metric.ball z r) :=
    IntegrableOn.mono_set
      (memLp_weakDifferential_apply_linear_sub_on_ball hu a hball
        Pᗮ.starProjection).norm.integrable_sq hcontain
  have hJ : J ≤ 3 * (A + H + r ^ 2 * T) :=
    average_normal_center_le_three_components_commonBall hu P a z hinner hRi
  have hQT : TQ * ‖v‖ ^ 2 = T * ‖v‖ ^ 2 + J :=
    average_orthogonal_extension_commonBall hu P
      (Pᗮ.starProjection_apply_mem (z - a)) hinner
  have hS := mul_le_mul_of_nonneg_right
    (weakSymmetryEnergy_le_tangential_add_radial hu Q z hinner) (sq_nonneg ‖v‖)
  have hTm := mul_le_mul_of_nonneg_right hT (sq_nonneg ‖v‖)
  have hJm := mul_le_mul_of_nonneg_left hJ (sq_nonneg r)
  have hAm := mul_le_mul_of_nonneg_left hA (sq_nonneg r)
  have hTr := mul_le_mul_of_nonneg_left hT (sq_nonneg r)
  have hQTm := congrArg (fun t : ℝ => r ^ 2 * t) hQT
  change weakSymmetryEnergy hu Q z r * ‖v‖ ^ 2 ≤
    (3 * ‖v‖ ^ 2 + 18 * r ^ 2) * D + (2 * ‖v‖ ^ 2 + 9 * r ^ 2) * H
  change weakSymmetryEnergy hu Q z r * ‖v‖ ^ 2 ≤
    (3 * r ^ 2 * TQ + 2 * H) * ‖v‖ ^ 2 at hS
  nlinarith only [hS, hTm, hJm, hAm, hTr, hQTm]

private theorem normal_center_sq_le_of_common_ball_energy
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) {k : ℕ} (hP : Module.finrank ℝ P = k)
    {a z : E} {r δ ε η : ℝ}
    (hlocal : IsQuantitativelySymmetric hu k δ z r)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε z r)
    (hδη : δ ≤ η)
    (hTP : r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y) ≤ η)
    (hRP : (⨍ y in Metric.ball z r,
      ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2) ≤ η)
    (hRi : IntegrableOn (fun y =>
      ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2) (Metric.ball z r))
    (hsmall : 14 * η ≤ ε) :
    ε * ‖Pᗮ.starProjection (z - a)‖ ^ 2 ≤ 72 * η * r ^ 2 := by
  classical
  let v := Pᗮ.starProjection (z - a)
  let ρ : ℝ := ‖v‖ ^ 2
  have hη : 0 ≤ η := hlocal.tolerance_pos.le.trans hδη
  have hρ : 0 ≤ ρ := sq_nonneg _
  by_cases hv : v = 0
  · change ε * ‖v‖ ^ 2 ≤ 72 * η * r ^ 2
    simp only [hv, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  let Q := P ⊔ Submodule.span ℝ ({v} : Set E)
  have hvP : v ∈ Pᗮ := Pᗮ.starProjection_apply_mem (z - a)
  have hQ : Module.finrank ℝ Q = k + 1 := by
    simpa only [Q, hP] using finrank_orthogonal_adjoin_commonBall P hvP hv
  let T : ℝ := ⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu P y
  let TQ : ℝ := ⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu Q y
  let R : ℝ := ⨍ y in Metric.ball z r,
    ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2
  let H : ℝ := ⨍ y in Metric.ball z r, ‖weakDifferential hu y (y - z)‖ ^ 2
  let J : ℝ := ⨍ y in Metric.ball z r, ‖weakDifferential hu y v‖ ^ 2
  have hH : H ≤ 2 * δ := by
    obtain ⟨L, _, hL⟩ := hlocal.2.2
    exact (radial_average_le_two_mul_weakSymmetryEnergy hu L z hlocal.2.1).trans
      (mul_le_mul_of_nonneg_left hL.le (by norm_num))
  have hJ : J ≤ 12 * η := by
    have hh : J ≤ 3 * (R + H + r ^ 2 * T) :=
      average_normal_center_le_three_components_commonBall hu P a z hlocal.2.1 hRi
    change R ≤ η at hRP
    change r ^ 2 * T ≤ η at hTP
    nlinarith only [hh, hRP, hH, hTP, hδη]
  have hQT : TQ * ρ = T * ρ + J :=
    average_orthogonal_extension_commonBall hu P hvP hlocal.2.1
  have hscore : ε ≤ 3 * r ^ 2 * TQ + 2 * H :=
    (le_of_not_gt fun hlt => hn ⟨hlocal.1, hlocal.2.1, Q, hQ, hlt⟩).trans
      (weakSymmetryEnergy_le_tangential_add_radial hu Q z hlocal.2.1)
  have hsm := mul_le_mul_of_nonneg_right hscore hρ
  have hTm := mul_le_mul_of_nonneg_right hTP hρ
  change r ^ 2 * T * ρ ≤ η * ρ at hTm
  have hHm : 2 * H * ρ ≤ 4 * η * ρ := by
    have hh := mul_le_mul_of_nonneg_right hH hρ
    have hd := mul_le_mul_of_nonneg_right hδη hρ
    nlinarith only [hh, hd]
  have hJm := mul_le_mul_of_nonneg_left hJ (sq_nonneg r)
  have hQTm := congrArg (fun t : ℝ => r ^ 2 * t) hQT
  have hbudget := mul_le_mul_of_nonneg_right hsmall hρ
  change ε * ρ ≤ 72 * η * r ^ 2
  nlinarith only [hsm, hTm, hHm, hJm, hQTm, hbudget]

/-- A chosen symmetry plane on a containing ball has small normal offset from
the common center when that common ball has no extra symmetry direction.
The positive scale and local domain are supplied by actual local symmetry. -/
theorem norm_normal_center_sq_le_of_symmetry_on_containing_ball
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) {k : ℕ} (hP : Module.finrank ℝ P = k)
    {a z : E} {r R δ ε : ℝ} (hrR : r ≤ R)
    (hball : Metric.ball a R ⊆ Ω)
    (hcontain : Metric.ball z r ⊆ Metric.ball a R)
    (hscore : weakSymmetryEnergy hu P a R < δ)
    (hlocal : IsQuantitativelySymmetric hu k δ z r)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε z r)
    (hsmall : 14 * ((R / r) ^ d * δ) ≤ ε) :
    ε * ‖Pᗮ.starProjection (z - a)‖ ^ 2 ≤ 72 * ((R / r) ^ d * δ) * r ^ 2 := by
  have hp1 : 1 ≤ (R / r) ^ d := one_le_pow₀
    ((le_div_iff₀ hlocal.1).mpr (by simpa only [one_mul] using hrR))
  have hδ := hlocal.tolerance_pos
  have hδη : δ ≤ (R / r) ^ d * δ := by nlinarith only [hp1, hδ]
  have hh := symmetry_components_on_contained_ball hu P hlocal.1 hrR hball hcontain hscore
  have hRiOuter : IntegrableOn (fun y =>
      ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2) (Metric.ball a R) :=
    (memLp_weakDifferential_apply_linear_sub_on_ball
      hu a hball Pᗮ.starProjection).norm.integrable_sq
  have hRi := hRiOuter.mono_set hcontain
  exact normal_center_sq_le_of_common_ball_energy hu P hP hlocal hn hδη hh.1 hh.2 hRi hsmall

end DeGiorgi
end

/-! Same-ball normal-shift comparison from the actual scores.
Source: working2026-10-26-v83, Chapter9, shifted common-ball corollary. -/

open Set Metric EuclideanGeometry
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Actual same-rank scores on containing balls and no extra symmetry on the
common ball control independently shifted planes in one open clipping ball.
The shift hypothesis is an explicit normal-displacement bound, not a plane
comparison premise. The actual shifted base anchor supplies the inner margin. -/
theorem hausdorffEDist_inter_ball_le_of_symmetry_and_normal_shifts
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P Q : Submodule ℝ E) {k : ℕ}
    (hP : Module.finrank ℝ P = k) (hQ : Module.finrank ℝ Q = k)
    {a b z x a₀ v w : E} {ℓ R S ρ K δ ε σ : ℝ}
    (hℓR : ℓ ≤ R) (hℓS : ℓ ≤ S)
    (hballP : ball a R ⊆ Ω) (hballQ : ball b S ⊆ Ω)
    (hcontainP : ball z ℓ ⊆ ball a R) (hcontainQ : ball z ℓ ⊆ ball b S)
    (hscoreP : weakSymmetryEnergy hu P a R < δ)
    (hscoreQ : weakSymmetryEnergy hu Q b S < δ)
    (hlocal : IsQuantitativelySymmetric hu k δ z ℓ)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε z ℓ)
    (hcenter : z = a ∨ z = b)
    (hRK : (R / ℓ) ^ d ≤ K) (hSK : (S / ℓ) ^ d ≤ K)
    (hbudget : (20000 : ℝ) ^ 2 * K * δ ≤ ε)
    (hρ : 0 < ρ) (hℓρ : ℓ ≤ 500 * ρ) (hxz : dist x z ≤ 2 * ρ)
    (ha₀ : a₀ ∈ AffineSubspace.mk' (a + v) P) (ha₀x : dist a₀ x ≤ ρ / 4)
    (hshift : ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖ ≤ σ * ρ)
    (hmarginBudget : 5000 * Real.sqrt (K * δ / ε) + σ ≤ 1 / 4) :
    hausdorffEDist ((AffineSubspace.mk' (a + v) P : Set E) ∩ ball x ρ)
      ((AffineSubspace.mk' (b + w) Q : Set E) ∩ ball x ρ) ≤
      ENNReal.ofReal ((20000 * Real.sqrt (K * δ / ε) + 4 * σ) * ρ) := by
  let t := Real.sqrt (K * δ / ε)
  have hℓ : 0 < ℓ := hlocal.1
  have hR : 0 < R := hℓ.trans_le hℓR
  have hS : 0 < S := hℓ.trans_le hℓS
  have hδ : 0 < δ := hlocal.tolerance_pos
  have hK1 : 1 ≤ K := (one_le_pow₀
    ((le_div_iff₀ hlocal.1).mpr (by simpa only [one_mul] using hℓR))).trans hRK
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hKδ : 0 < K * δ := mul_pos hK hδ
  have hε : 0 < ε := (by positivity : 0 < (20000 : ℝ) ^ 2 * K * δ).trans_le hbudget
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = K * δ / ε := Real.sq_sqrt (by positivity)
  have hηP : (R / ℓ) ^ d * δ ≤ K * δ :=
    mul_le_mul_of_nonneg_right hRK hδ.le
  have hηQ : (S / ℓ) ^ d * δ ≤ K * δ :=
    mul_le_mul_of_nonneg_right hSK hδ.le
  have hsmallP : 14 * ((R / ℓ) ^ d * δ) ≤ ε := by
    nlinarith only [hηP, hKδ, hbudget]
  have hsmallQ : 14 * ((S / ℓ) ^ d * δ) ≤ ε := by
    nlinarith only [hηQ, hKδ, hbudget]
  have hgap : ‖P.starProjection - Q.starProjection‖ ≤ 10 * t := by
    apply (norm_starProjection_sub_le_of_symmetry_on_containing_balls hu P Q hP hQ
      hℓR hℓS hballP hballQ hcontainP hcontainQ hscoreP hscoreQ hlocal hn hε).trans
    have hη : max ((R / ℓ) ^ d) ((S / ℓ) ^ d) * δ ≤ K * δ :=
      mul_le_mul_of_nonneg_right (max_le hRK hSK) hδ.le
    have hs : Real.sqrt (19 * (max ((R / ℓ) ^ d) ((S / ℓ) ^ d) * δ) / ε) ≤
        5 * t := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), mul_pow, htsq]
      rw [mul_div_assoc]
      have hh := div_le_div_of_nonneg_right hη hε.le
      nlinarith only [hh, div_nonneg hKδ.le hε.le]
    linarith only [hs]
  have hnormalP : ‖Pᗮ.starProjection (z - a)‖ ≤ 9 * t * ℓ := by
    have hs := norm_normal_center_sq_le_of_symmetry_on_containing_ball hu P hP hℓR
      hballP hcontainP hscoreP hlocal hn hsmallP
    have hηm := mul_le_mul_of_nonneg_right hηP (sq_nonneg ℓ)
    have hid : ε * (9 * t * ℓ) ^ 2 = 81 * (K * δ) * ℓ ^ 2 := by
      rw [mul_pow, mul_pow, htsq]
      field_simp [ne_of_gt hε]
      ring
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (mul_le_mul_iff_right₀ hε).mp
    rw [hid]
    nlinarith only [hs, hηm, mul_nonneg hKδ.le (sq_nonneg ℓ)]
  have hnormalQ : ‖Qᗮ.starProjection (z - b)‖ ≤ 9 * t * ℓ := by
    have hs := norm_normal_center_sq_le_of_symmetry_on_containing_ball hu Q hQ hℓS
      hballQ hcontainQ hscoreQ hlocal hn hsmallQ
    have hηm := mul_le_mul_of_nonneg_right hηQ (sq_nonneg ℓ)
    have hid : ε * (9 * t * ℓ) ^ 2 = 81 * (K * δ) * ℓ ^ 2 := by
      rw [mul_pow, mul_pow, htsq]
      field_simp [ne_of_gt hε]
      ring
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (mul_le_mul_iff_right₀ hε).mp
    rw [hid]
    nlinarith only [hs, hηm, mul_nonneg hKδ.le (sq_nonneg ℓ)]
  have hoff : dist
      (orthogonalProjection (AffineSubspace.mk' a P) z : E)
      (orthogonalProjection (AffineSubspace.mk' b Q) z : E) ≤ 9 * t * ℓ := by
    rcases hcenter with rfl | rfl
    · rw [orthogonalProjection_eq_self_iff.mpr (AffineSubspace.self_mem_mk' _ P),
        dist_orthogonalProjection_eq_infDist,
        AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal]
      exact hnormalQ
    · rw [orthogonalProjection_eq_self_iff.mpr (AffineSubspace.self_mem_mk' _ Q),
        dist_comm, dist_orthogonalProjection_eq_infDist,
        AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal]
      exact hnormalP
  have htube : 9 * t * ℓ + 10 * t * (ρ + dist x z) ≤ 5000 * t * ρ := by
    have h₁ := mul_le_mul_of_nonneg_left hℓρ (by positivity : 0 ≤ 9 * t)
    have h₂ := mul_le_mul_of_nonneg_left hxz (by positivity : 0 ≤ 10 * t)
    nlinarith only [h₁, h₂, mul_nonneg ht hρ.le]
  have herrorSmall : 9 * t * ℓ + ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖ +
      10 * t * (ρ + dist x z) ≤ ρ / 4 := by
    have hh := mul_le_mul_of_nonneg_right hmarginBudget hρ.le
    change (5000 * t + σ) * ρ ≤ (1 / 4 : ℝ) * ρ at hh
    nlinarith only [htube, hshift, hh]
  have hmargin : dist a₀ x +
      (9 * t * ℓ + ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖) +
      10 * t * dist a₀ z ≤ ρ / 2 := by
    have had : dist a₀ z ≤ ρ + dist x z :=
      (dist_triangle a₀ x z).trans (add_le_add (by linarith only [ha₀x, hρ]) le_rfl)
    have hh := mul_le_mul_of_nonneg_left had (by positivity : 0 ≤ 10 * t)
    linarith only [ha₀x, hh, herrorSmall]
  have hclip := AffineSubspace.hausdorffEDist_inter_ball_le_of_shifted_projection_bounds
    P Q a b v w hρ ha₀ hgap hoff hmargin
  apply hclip.trans
  apply ENNReal.ofReal_le_ofReal
  change 4 * (9 * t * ℓ + ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖ +
    10 * t * (ρ + dist x z)) ≤ (20000 * t + 4 * σ) * ρ
  nlinarith only [htube, hshift]

end DeGiorgi
end
