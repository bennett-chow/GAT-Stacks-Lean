/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularStopping
import HarmonicMaps.Analysis.HilbertSchmidt.OrthogonalExtension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Actual Sobolev symmetry localizes a
center relative to the SAME chosen global plane. The common ball and original
strict symmetry predicates are explicit; stationarity and the annular energy
baseline play no role. The shared quantitative input is the unit-radius symmetry/nonsymmetry pair;
the original good-radius theorem is a thin adapter.

Source: Chow--Jiang--Naber, Chapter9, working v66,
`l:annular_decomp:good_center_localization` and
`l:annular_decomp:interior_window_family`.
-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

private theorem norm_sub_add_sq_le_three
    {F : Type*} [NormedAddCommGroup F] (u v w : F) :
    ‖u - v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have ht : ‖u - v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u - v) w).trans (add_le_add (norm_sub_le u v) le_rfl)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [hsq, sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖),
    sq_nonneg (‖v‖ - ‖w‖)]

private theorem normal_center_direction_sq_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) (P : Submodule ℝ E) (a z y : E) (hy : ‖y - z‖ ≤ 1) :
    ‖A (Pᗮ.starProjection (z - a))‖ ^ 2 ≤
      3 * (16 * (A.comp P.subtypeL).hilbertSchmidtInner (A.comp P.subtypeL) +
        ‖A (Pᗮ.starProjection (y - a))‖ ^ 2 + ‖A (y - z)‖ ^ 2) := by
  have he : Pᗮ.starProjection (z - a) =
      Pᗮ.starProjection (y - a) - (y - z) + P.starProjection (y - z) := by
    simp only [Submodule.starProjection_orthogonal_val, map_sub]
    abel
  have hT := ContinuousLinearMap.hilbertSchmidtInner_self_nonneg (A.comp P.subtypeL)
  have hp := A.norm_apply_starProjection_sq_le P (y - z)
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hp' : ‖A (P.starProjection (y - z))‖ ^ 2 ≤
      (A.comp P.subtypeL).hilbertSchmidtInner (A.comp P.subtypeL) := by
    have hm := mul_le_mul_of_nonneg_left hnorm hT
    norm_num only [one_pow, mul_one] at hm
    exact hp.trans hm
  rw [he, map_add, map_sub]
  have ht := norm_sub_add_sq_le_three (A (Pᗮ.starProjection (y - a)))
    (A (y - z)) (A (P.starProjection (y - z)))
  nlinarith only [ht, hp', hT]

namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Actual common-ball symmetry and failure of one extra symmetry direction
bound the center's normal displacement from the chosen global plane. -/
theorem norm_starProjection_sq_le_of_quantitative_symmetry
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) {k : ℕ} (hP : Module.finrank ℝ P = k)
    {a z : E} {δ ε : ℝ}
    (hball : Metric.ball a 4 ⊆ Ω)
    (hcontain : Metric.ball z 1 ⊆ Metric.ball a 4)
    (hglobal : weakSymmetryEnergy hu P a 4 < δ)
    (hlocal : IsQuantitativelySymmetric hu k δ z 1)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε z 1)
    (hsmall : 10 * (4 : ℝ) ^ d * δ ≤ ε) :
    ε * ‖Pᗮ.starProjection (z - a)‖ ^ 2 ≤ 64 * (4 : ℝ) ^ d * δ := by
  classical
  let p : ℝ := 4 ^ d
  let v : E := Pᗮ.starProjection (z - a)
  let ρ : ℝ := ‖v‖ ^ 2
  have hp1 : 1 ≤ p := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have hδ : 0 < δ := (weakSymmetryEnergy_nonneg hu P a 4).trans_lt hglobal
  have hρ : 0 ≤ ρ := sq_nonneg _
  by_cases hv : v = 0
  · change ε * ‖v‖ ^ 2 ≤ 64 * p * δ
    simp only [hv, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  let Q := P ⊔ Submodule.span ℝ ({v} : Set E)
  have hvP : v ∈ Pᗮ := Pᗮ.starProjection_apply_mem (z - a)
  have hvnot : v ∉ P := by
    intro hp
    exact hv (inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal hp hvP))
  have hQ := Submodule.finrank_sup_span_singleton hvnot
  have hQenergy (A : E →L[ℝ] F) :=
    A.hilbertSchmidtInner_sup_span_singleton_mul_norm_sq P hvP
  have hunit : Metric.ball z 1 ⊆ Ω := hcontain.trans hball
  let I : E → ℝ := fun y => 16 * weakTangentialEnergyDensity hu P y +
    ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2
  let G : ℝ := ⨍ y in Metric.ball z 1, I y
  let T : ℝ := ⨍ y in Metric.ball z 1, weakTangentialEnergyDensity hu P y
  let TQ : ℝ := ⨍ y in Metric.ball z 1, weakTangentialEnergyDensity hu Q y
  let H : ℝ := ⨍ y in Metric.ball z 1, ‖weakDifferential hu y (y - z)‖ ^ 2
  let J : ℝ := ⨍ y in Metric.ball z 1, ‖weakDifferential hu y v‖ ^ 2
  have hi : IntegrableOn I (Metric.ball a 4) :=
    (((integrable_weakTangentialEnergyDensity hu P).mono_set hball).const_mul 16).add
      (memLp_weakDifferential_apply_linear_sub_on_ball
        hu a hball Pᗮ.starProjection).norm.integrable_sq
  have hi0 : 0 ≤ᵐ[volume.restrict (Metric.ball a 4)] I :=
    Eventually.of_forall fun y => add_nonneg
      (mul_nonneg (by norm_num) (weakTangentialEnergyDensity_nonneg hu P y)) (sq_nonneg _)
  have hG : G ≤ p * δ := by
    have hcomp := average_ball_le_mul_average_ball_of_subset volume z a
      (by norm_num : (0 : ℝ) < 1) hcontain hi hi0
    have hid : (⨍ y in Metric.ball a 4, I y) = weakSymmetryEnergy hu P a 4 := by
      simp only [I, weakSymmetryEnergy, show (4 : ℝ) ^ 2 = 16 by norm_num]
    simp only [div_one, finrank_euclideanSpace_fin, hid] at hcomp
    exact hcomp.trans (mul_le_mul_of_nonneg_left hglobal.le hp0)
  have hTi := (integrable_weakTangentialEnergyDensity hu P).mono_set hunit
  have hHi : IntegrableOn (fun y => ‖weakDifferential hu y (y - z)‖ ^ 2)
      (Metric.ball z 1) := by
    simpa only [ContinuousLinearMap.id_apply] using!
      (memLp_weakDifferential_apply_linear_sub_on_ball
        hu z hunit (ContinuousLinearMap.id ℝ E)).norm.integrable_sq
  have hJi : IntegrableOn (fun y => ‖weakDifferential hu y v‖ ^ 2)
      (Metric.ball z 1) :=
    ((memLp_weakDifferential_apply hu v).mono_measure
      (Measure.restrict_mono hunit le_rfl)).norm.integrable_sq
  have hT : 16 * T ≤ G := by
    change 16 * (⨍ y in Metric.ball z 1, weakTangentialEnergyDensity hu P y) ≤ G
    rw [← average_const_mul]
    exact average_mono_ae (hTi.const_mul 16) (hi.mono_set hcontain)
      (Eventually.of_forall fun y => le_add_of_nonneg_right (sq_nonneg _))
  have hH : H ≤ 2 * δ := by
    obtain ⟨L, _, hL⟩ := hlocal.2.2
    exact (radial_average_le_two_mul_weakSymmetryEnergy hu L z hunit).trans
      (mul_le_mul_of_nonneg_left hL.le (by norm_num))
  have hJ : J ≤ 3 * (p + 2) * δ := by
    have hadd := average_add (hi.mono_set hcontain) hHi
    simp only [Pi.add_apply] at hadd
    have hh : J ≤ 3 * (G + H) := by
      rw [← hadd, ← average_const_mul]
      apply average_mono_ae hJi (((hi.mono_set hcontain).add hHi).const_mul 3)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
      exact normal_center_direction_sq_le (weakDifferential hu y) P a z y
        (show ‖y - z‖ ≤ 1 from
          (show ‖y - z‖ < 1 by simpa only [Metric.mem_ball, dist_eq_norm] using hy).le)
    nlinarith only [hh, hG, hH]
  have hQT : TQ * ρ = T * ρ + J := by
    have he : (fun y => weakTangentialEnergyDensity hu Q y * ρ) =
        fun y => weakTangentialEnergyDensity hu P y * ρ + ‖weakDifferential hu y v‖ ^ 2 := by
      funext y
      exact hQenergy (weakDifferential hu y)
    have he' := congrArg (fun f : E → ℝ => ⨍ y in Metric.ball z 1, f y) he
    have hadd := average_add (hTi.mul_const ρ) hJi
    simp only [Pi.add_apply, average_mul_const] at hadd he'
    exact he'.trans hadd
  have hscore : ε ≤ 3 * TQ + 2 * H := by
    have hnscore : ε ≤ weakSymmetryEnergy hu Q z 1 :=
      le_of_not_gt fun hlt => hn ⟨by norm_num, hunit, Q,
        by simpa only [Q, v, hP] using hQ, hlt⟩
    have hb := weakSymmetryEnergy_le_tangential_add_radial hu Q z hunit
    norm_num only [one_pow, mul_one] at hb
    exact hnscore.trans hb
  have hTm : 16 * T * ρ ≤ p * δ * ρ :=
    mul_le_mul_of_nonneg_right (hT.trans hG) hρ
  have hHm : 2 * H * ρ ≤ 4 * δ * ρ := by
    have hh := mul_le_mul_of_nonneg_right hH hρ
    nlinarith only [hh]
  have hscorem := mul_le_mul_of_nonneg_right hscore hρ
  have hcoefficient : (3 * p / 16 + 4) * δ ≤ ε / 2 := by
    have hpd := mul_le_mul_of_nonneg_right hp1 hδ.le
    change 10 * p * δ ≤ ε at hsmall
    nlinarith only [hpd, hsmall, hδ]
  have hcoefficientm := mul_le_mul_of_nonneg_right hcoefficient hρ
  have habsorb : ε * ρ ≤ 18 * (p + 2) * δ := by
    nlinarith only [hscorem, hQT, hTm, hHm, hJ, hcoefficientm]
  change ε * ρ ≤ 64 * p * δ
  have hpd := mul_le_mul_of_nonneg_right hp1 hδ.le
  nlinarith only [habsorb, hpd, mul_nonneg hp0 hδ.le]

/-- Actual unit-radius quantitative symmetry and higher nonsymmetry place
its center within a quarter of the cap of the global plane. The squared
normal-distance estimate is converted using the explicit cap budget. -/
theorem infDist_global_plane_le_quarter_cap_of_quantitative_symmetry
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) {k : ℕ} (hP : Module.finrank ℝ P = k)
    {δ ε R : ℝ} {z : E} (hz : z ∈ Metric.ball (0 : E) 3)
    (hball : Metric.ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P 0 4 < δ)
    (hlocal : IsQuantitativelySymmetric hu k δ z 1 ∧
      ¬ IsQuantitativelySymmetric hu (k + 1) ε z 1)
    (hR : 0 < R) (hR2 : R ≤ 2)
    (hbudget : 1024 * (4 : ℝ) ^ d * δ ≤ ε * R ^ 2) :
    Metric.infDist z (P : Set E) ≤ R / 4 := by
  have hδ : 0 < δ := (weakSymmetryEnergy_nonneg hu P 0 4).trans_lt hglobal
  have hp : 0 < (4 : ℝ) ^ d := by positivity
  have hε : 0 < ε := by
    have hpos : 0 < ε * R ^ 2 := (by positivity : 0 < 1024 * (4 : ℝ) ^ d * δ).trans_le hbudget
    rcases mul_pos_iff.mp hpos with h | h
    · exact h.1
    · exact False.elim ((not_lt_of_ge (sq_nonneg R)) h.2)
  have hRpow : R ^ 2 ≤ 4 := by nlinarith only [hR, hR2]
  have hsmall : 10 * (4 : ℝ) ^ d * δ ≤ ε := by
    have hb := hbudget.trans (mul_le_mul_of_nonneg_left hRpow hε.le)
    have hpδ : 0 < (4 : ℝ) ^ d * δ := mul_pos hp hδ
    nlinarith only [hb, hpδ]
  have hcontain : Metric.ball z 1 ⊆ Metric.ball (0 : E) 4 := by
    apply Metric.ball_subset_ball'
    simp only [Metric.mem_ball] at hz
    linarith only [hz]
  have hn := norm_starProjection_sq_le_of_quantitative_symmetry hu P hP hball hcontain
    hglobal hlocal.1 hlocal.2 hsmall
  have hsq : ε * ‖Pᗮ.starProjection (z - 0)‖ ^ 2 ≤ ε * (R / 4) ^ 2 := by
    have hc : 64 * (4 : ℝ) ^ d * δ ≤ ε * (R / 4) ^ 2 := by
      nlinarith only [hbudget]
    exact hn.trans hc
  have hnorm : ‖Pᗮ.starProjection (z - 0)‖ ≤ R / 4 := by
    have hh := (mul_le_mul_iff_right₀ hε).mp hsq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh
  simpa only [sub_zero, Submodule.norm_starProjection_eq_infDist,
    Submodule.orthogonal_orthogonal] using hnorm

/-- Every actual certified good center is within a quarter of the cap of the
global plane, under an explicit dimension/cap-dependent tolerance budget. The
energy conjunct of `annularGoodRadius` is retained but is not used here. -/
theorem annularGoodRadius.infDist_global_plane_le_quarter_cap
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P : Submodule ℝ E) {k : ℕ} (hP : Module.finrank ℝ P = k)
    {D : Set E} (hD : D ⊆ Metric.ball (0 : E) 3)
    {δ ε Λ R q : ℝ} {z : E}
    (hball : Metric.ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P 0 4 < δ)
    (hgood : annularGoodRadius hu D k δ ε Λ z q)
    (hR : 0 < R) (hR2 : R ≤ 2) (hqR : q ≤ R)
    (hbudget : 1024 * (4 : ℝ) ^ d * δ ≤ ε * R ^ 2) :
    Metric.infDist z (P : Set E) ≤ R / 4 := by
  have hz : z ∈ Metric.ball (0 : E) 3 := hD hgood.1
  have hunit : Metric.ball z 1 ⊆ Ω := by
    apply Set.Subset.trans ?_ hball
    apply Metric.ball_subset_ball'
    have hz' : dist z 0 < 3 := hz
    linarith only [hz']
  exact infDist_global_plane_le_quarter_cap_of_quantitative_symmetry hu P hP hz
    hball hglobal (hgood.2.1 1 (by linarith only [hqR, hR2]) hunit) hR hR2 hbudget

end DeGiorgi
