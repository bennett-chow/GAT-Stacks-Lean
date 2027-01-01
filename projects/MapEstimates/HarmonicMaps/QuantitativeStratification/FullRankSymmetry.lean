/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.TangentialEnergyMeasure
import HarmonicMaps.Analysis.Sobolev.ClassicalEnergy
import HarmonicMaps.Analysis.Sobolev.GeometricEnergyDrop

/-!
# Full-dimensional symmetry from a small original baseline

Source: Chapter9, `c:annular_decomp:full_rank_first_scale`, working book v106.
The full-rank branch is separate from the proper-rank Gram construction.
All powers with exponent 2-d are real powers, including dimensions one and two.
-/

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Full-dimensional tangential energy is the actual total weak energy. -/
theorem weakTangentialEnergyDensity_top
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (x : E) :
    weakTangentialEnergyDensity hu ⊤ x = weakEnergyDensity hu x := by
  simp only [weakTangentialEnergyDensity_eq_sum_norm_starProjection_weakGrad,
    Submodule.starProjection_top, ContinuousLinearMap.id_apply,
    weakEnergyDensity_eq_sum_norm_weakGrad]

private theorem fullRank_unit_volume_pos :
    0 < volume.real (ball (0 : E) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne

/-- At top rank the score is exactly classical scaled energy divided by unit volume. -/
theorem weakSymmetryEnergy_top_eq_scaledDirichletEnergy
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (a : E) {r : ℝ} (hr : 0 < r) :
    weakSymmetryEnergy hu ⊤ a r =
      (volume.real (ball (0 : E) 1))⁻¹ * scaledDirichletEnergy hu a r := by
  have hv : volume.real (ball a r) =
      r ^ d * volume.real (ball (0 : E) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume a hr,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
  simp only [weakSymmetryEnergy, weakTangentialEnergyDensity_top,
    Submodule.top_orthogonal_eq_bot, Submodule.starProjection_bot,
    zero_apply, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  rw [setAverage_eq, smul_eq_mul, integral_const_mul, hv, scaledDirichletEnergy,
    Real.rpow_sub hr, Real.rpow_two, Real.rpow_natCast]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

private theorem fullRank_integral_eight_le_energy_sixteen
    (o : E) (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)) :
    (∫ x in ball o 8, weakEnergyDensity hu x) ≤
      ((4 / 3 : ℝ) / (16 : ℝ) ^ (2 - (d : ℝ))) *
        regularizedDirichletEnergy hu o 16 := by
  let w : E → ℝ := fun x => max (1 - 2 * (‖x - o‖ ^ 2 / (2 * (16 : ℝ) ^ 2))) 0
  have hw : IntegrableOn (fun x => weakEnergyDensity hu x * w x) (ball o 20) :=
    (integrable_weakEnergyDensity hu).mul_continuousOn_of_subset
      (by fun_prop) measurableSet_ball isBounded_ball.isCompact_closure subset_closure
  have hb : ball o (8 : ℝ) ⊆ ball o 20 := ball_subset_ball (by norm_num)
  have hsmall : (3 / 4 : ℝ) * (∫ x in ball o 8, weakEnergyDensity hu x) ≤
      ∫ x in ball o 8, weakEnergyDensity hu x * w x := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((integrable_weakEnergyDensity hu).mono_set hb |>.const_mul _)
      (hw.mono_set hb)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with x hx
    have hx' : ‖x - o‖ < 8 := by simpa only [mem_ball, dist_eq_norm] using hx
    have hwlow : (3 / 4 : ℝ) ≤ w x := by
      have hsq : ‖x - o‖ ^ 2 < 64 := by nlinarith [norm_nonneg (x - o)]
      apply le_trans _ (le_max_left _ _)
      norm_num
      nlinarith only [hsq]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hwlow (weakEnergyDensity_nonneg hu x)
  have hlarge : (∫ x in ball o 8, weakEnergyDensity hu x * w x) ≤
      ∫ x in ball o 20, weakEnergyDensity hu x * w x :=
    setIntegral_mono_set hw (Eventually.of_forall fun x =>
      mul_nonneg (weakEnergyDensity_nonneg hu x) (le_max_right _ _))
      (Eventually.of_forall hb)
  have hh := hsmall.trans hlarge
  have hp : 0 < (16 : ℝ) ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have heq : regularizedDirichletEnergy hu o 16 =
      (16 : ℝ) ^ (2 - (d : ℝ)) *
        ∫ x in ball o 20, weakEnergyDensity hu x * w x := rfl
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  rw [heq]
  nlinarith only [hh, hp]

/-- A small original-center scale-sixteen energy gives full-rank symmetry and
actual density pinching on every center in the original two-ball. -/
theorem exists_full_rank_small_baseline_tolerance
    (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ > (0 : ℝ), ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
      {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu → regularizedDirichletEnergy hu o 16 < κ →
      ∀ x ∈ ball o 2,
        (∀ r, 0 < r → r ≤ 2 → IsQuantitativelySymmetric hu d δ x r) ∧
        (∀ ε r, ¬ IsQuantitativelySymmetric hu (d + 1) ε x r) ∧
        ∃ density : ℝ, 0 ≤ density ∧
          Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
          |regularizedDirichletEnergy hu x 4 - density| < δ := by
  let V : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let B : ℝ := (4 : ℝ) ^ (2 - (d : ℝ)) *
    ((4 / 3 : ℝ) / (16 : ℝ) ^ (2 - (d : ℝ)))
  have hV : 0 < V := fullRank_unit_volume_pos
  have hB : 0 < B := by dsimp only [B]; positivity
  let C : ℝ := (1 + V⁻¹) * B
  have hC : 0 < C := by dsimp only [C]; positivity
  let κ : ℝ := δ / (C + 1)
  have hκ : 0 < κ := div_pos hδ (by positivity)
  refine ⟨κ, hκ, ?_⟩
  intro n o u hu hstat hsmall x hx
  have h4 : ball x 4 ⊆ ball o 20 := by
    intro y hy
    exact lt_of_le_of_lt (dist_triangle y x o) (by
      have hx' := mem_ball.mp hx
      have hy' := mem_ball.mp hy
      linarith)
  have h48 : ball x 4 ⊆ ball o 8 := by
    intro y hy
    exact lt_of_le_of_lt (dist_triangle y x o) (by
      have hx' := mem_ball.mp hx
      have hy' := mem_ball.mp hy
      linarith)
  have h8 : ball o (8 : ℝ) ⊆ ball o 20 := ball_subset_ball (by norm_num)
  have he : scaledDirichletEnergy hu x 4 ≤ B * regularizedDirichletEnergy hu o 16 := by
    calc
      scaledDirichletEnergy hu x 4 ≤ (4 : ℝ) ^ (2 - (d : ℝ)) *
          ∫ y in ball o 8, weakEnergyDensity hu y := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_mono_set ((integrable_weakEnergyDensity hu).mono_set h8)
          (Eventually.of_forall (weakEnergyDensity_nonneg hu)) (Eventually.of_forall h48)
      _ ≤ _ := by
        simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left
          (fullRank_integral_eight_le_energy_sixteen o hu)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
  have hδbound : C * κ < δ := by
    dsimp only [κ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < C + 1)).mpr
    nlinarith only [hδ, hC]
  have hBδ : B * regularizedDirichletEnergy hu o 16 < δ := by
    have hBC : B ≤ C := by dsimp only [C]; nlinarith [inv_pos.mpr hV]
    exact ((mul_le_mul_of_nonneg_right hBC
      (regularizedDirichletEnergy_nonneg hu o (by norm_num))).trans_lt
      (mul_lt_mul_of_pos_left hsmall hC)).trans hδbound
  have hVBδ : V⁻¹ * (B * regularizedDirichletEnergy hu o 16) < δ := by
    have hVC : V⁻¹ * B ≤ C := by dsimp only [C]; nlinarith only [hB]
    have hh := (mul_le_mul_of_nonneg_right hVC
      (regularizedDirichletEnergy_nonneg hu o (by norm_num))).trans_lt
      (mul_lt_mul_of_pos_left hsmall hC)
    have hh' : V⁻¹ * (B * regularizedDirichletEnergy hu o 16) < C * κ := by
      simpa only [mul_assoc] using hh
    exact hh'.trans hδbound
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hr2
    refine ⟨hr, (ball_subset_ball (hr2.trans (by norm_num))).trans h4, ⊤,
      by simp only [finrank_top, finrank_euclideanSpace_fin], ?_⟩
    rw [weakSymmetryEnergy_top_eq_scaledDirichletEnergy hu x hr]
    have hm := hstat.monotoneOn_scaledDirichletEnergy measurableSet_ball x h4
      ⟨hr, hr2.trans (by norm_num)⟩ ⟨by norm_num, le_rfl⟩ (hr2.trans (by norm_num))
    exact (mul_le_mul_of_nonneg_left (hm.trans he) (inv_nonneg.mpr hV.le)).trans_lt hVBδ
  · intro ε r hsym
    obtain ⟨P, hP, _⟩ := hsym.2.2
    have hdim := P.finrank_le
    rw [finrank_euclideanSpace_fin, hP] at hdim
    omega
  · obtain ⟨density, hdensity, hlim⟩ := hstat.exists_regularizedEnergy_density
      measurableSet_ball isBounded_ball x (by norm_num : (0 : ℝ) < 4) h4
    refine ⟨density, hdensity, hlim, ?_⟩
    have hle := hstat.regularizedEnergy_density_le measurableSet_ball isBounded_ball x
      hlim (by norm_num : (0 : ℝ) < 4) h4
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (sub_le_self _ hdensity).trans_lt
      ((regularizedDirichletEnergy_le_scaledDirichletEnergy hu measurableSet_ball x
        (by norm_num) h4).trans he
        |>.trans_lt hBδ)

end DeGiorgi
