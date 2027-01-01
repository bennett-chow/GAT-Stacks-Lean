/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.RegularizedSpatialEnergy

import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergyCenter

/-!
# Original-source budgets for small covering balls

A small ball meeting the original unit ball has an admissible source, a
radius-independent rescaled energy bound and a controlled baseline excess.
This does not assert that a covering construction produces the required balls.

Source: Chow–Jiang–Naber, Chapter9,
`l:annular_decomp:small_ball_source_budget`, working revision2026-10-25-v58.
-/

open MeasureTheory Set Filter Metric
noncomputable section
namespace DeGiorgi

variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Every small ball meeting the original unit ball retains its source and
one radius-independent rescaled energy budget. Its whole-ball energy baseline
can exceed the original one only by the displayed center-translation error. -/
theorem IsDomainStationary.original_source_budget_of_small_ball_meets
    {o : E} {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {Λ M : ℝ}
    (henergy : (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ)
    (hM : ∀ y ∈ ball o 1, regularizedDirichletEnergy hu y 16 ≤ M)
    {x : E} {r : ℝ} (hr : 0 < r) (hr32 : r ≤ 1 / 32)
    (hmeet : (ball x r ∩ ball o 1).Nonempty) :
    ball x (20 * r) ⊆ ball o 20 ∧
      ball (0 : E) 20 ⊆ (fun y => x + r • y) ⁻¹' ball o 20 ∧
      (∫ y in ball (0 : E) 20,
        weakEnergyDensity (fun j => (hu j).compAddSmul x hr.ne') y) ≤
          (20 : ℝ) ^ ((d : ℝ) - 2) * Λ ∧
      sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) '' ball x r) ≤
        M + 4 * (16 : ℝ) ^ (1 - (d : ℝ)) * Λ * r := by
  obtain ⟨p, hpx, hpo⟩ := hmeet
  have hpx' : dist x p < r := by simpa only [mem_ball, dist_comm] using hpx
  have hpo' : dist p o < 1 := hpo
  have hxo : dist x o < 1 + r := by
    have ht := dist_triangle x p o
    linarith only [ht, hpx', hpo']
  have hball1 : ball x 1 ⊆ ball o 20 := by
    apply ball_subset_ball'
    linarith only [hxo, hr32]
  have hr20 : r * 20 ≤ 1 := by linarith only [hr32]
  have hsource : ball x (20 * r) ⊆ ball o 20 := by
    apply ball_subset_ball'
    linarith only [hxo, hr32]
  have hpull : ball (0 : E) 20 ⊆ (fun y => x + r • y) ⁻¹' ball o 20 :=
    ball_subset_blowup_domain x hball1 hr hr20
  have hblow := h.integral_weakEnergyDensity_blowup_le measurableSet_ball x
    (by norm_num : (0 : ℝ) < 1) hball1 hr (by norm_num : (0 : ℝ) < 20) hr20
  have houter := h.scaledDirichletEnergy_le_total_energy measurableSet_ball x
    hball1 (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ))
  have hbound : (∫ y in ball (0 : E) 20,
      weakEnergyDensity (fun j => (hu j).compAddSmul x hr.ne') y) ≤
        (20 : ℝ) ^ ((d : ℝ) - 2) * Λ :=
    hblow.trans (mul_le_mul_of_nonneg_left (houter.trans henergy)
      (Real.rpow_nonneg (by norm_num) _))
  have hE0 : 0 ≤ ∫ y in ball o 20, weakEnergyDensity hu y :=
    integral_nonneg (weakEnergyDensity_nonneg hu)
  have hΛ : 0 ≤ Λ := hE0.trans henergy
  have hA : 0 ≤ (16 : ℝ) ^ (1 - (d : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hLip := lipschitzWith_regularizedDirichletEnergy_center hu
    measurableSet_ball isBounded_ball (by norm_num : (0 : ℝ) < 16)
  have hupper (y : E) (hy : y ∈ ball x r) :
      regularizedDirichletEnergy hu y (16 * r) ≤
        M + 4 * (16 : ℝ) ^ (1 - (d : ℝ)) * Λ * r := by
    have hyx : dist y x < r := hy
    have hyp : dist y p < 2 * r := by
      have ht := dist_triangle y x p
      linarith only [ht, hyx, hpx']
    have hdiff := hLip.dist_le_mul y p
    simp only [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) hE0),
      Real.dist_eq] at hdiff
    have hdiff' : regularizedDirichletEnergy hu y 16 -
        regularizedDirichletEnergy hu p 16 ≤
          4 * (16 : ℝ) ^ (1 - (d : ℝ)) * Λ * r := by
      apply (le_abs_self _).trans (hdiff.trans ?_)
      have hh := mul_le_mul
        (mul_le_mul_of_nonneg_left henergy (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA))
        hyp.le dist_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) hΛ)
      nlinarith only [hh]
    have hyball : ball y 16 ⊆ ball o 20 := by
      apply ball_subset_ball'
      have ht := dist_triangle y x o
      linarith only [ht, hyx, hxo, hr32]
    have h16r : 0 < 16 * r := by positivity
    have h16r16 : 16 * r ≤ 16 := by linarith only [hr32]
    have hmono := h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball
      y hyball ⟨h16r, h16r16⟩ ⟨by norm_num, le_rfl⟩ h16r16
    linarith only [hmono, hdiff', hM p hpo]
  refine ⟨hsource, hpull, hbound, ?_⟩
  apply csSup_le ((nonempty_ball.mpr hr).image _)
  rintro t ⟨y, hy, rfl⟩
  exact hupper y hy

end DeGiorgi
end

/-!
# Literal child witnesses from one original source

This adapter reuses the proved source-budget and energy-scaling
lemmas. A retained small ball gives the actual restricted Sobolev witness on
B20, its domain stationarity, one radius-independent energy budget, and exact
transport of its baseline. No covering, localization, or mass output is assumed.

Source: Chow--Jiang--Naber, Chapter9, revision 2026-10-27-v115,
`l:annular_decomp:small_ball_source_budget` and
`l:annular_decomp:cumulative_baseline_conditional`.
-/

open Set Metric MeasureTheory
noncomputable section
namespace DeGiorgi

/-- Every positive small ball meeting the original unit ball has an actual
stationary child witness on B20. The child energy budget is uniform in its
center and radius, and its baseline is the original map's matching supremum.
The baseline excess is derived relative to the actual original supremum. -/
theorem IsDomainStationary.exists_restricted_child_witness_of_small_ball_meets
    {d n : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)}
    (h : IsDomainStationary hu) {Λ : ℝ}
    (henergy : (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hr32 : r ≤ 1 / 32)
    (hmeet : (ball x r ∩ ball o 1).Nonempty) :
    ball x (20 * r) ⊆ ball o 20 ∧
      ∃ hpull : ball (0 : EuclideanSpace ℝ (Fin d)) 20 ⊆
          (fun z => x + r • z) ⁻¹' ball o 20,
        let hv := fun j => ((hu j).compAddSmul x hr.ne').restrict isOpen_ball hpull
        IsDomainStationary hv ∧
        (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
          weakEnergyDensity hv z) ≤ (20 : ℝ) ^ ((d : ℝ) - 2) * Λ ∧
        sSup ((fun z => regularizedDirichletEnergy hv z 16) ''
          ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
          sSup ((fun z => regularizedDirichletEnergy hu z (16 * r)) '' ball x r) ∧
        sSup ((fun z => regularizedDirichletEnergy hv z 16) ''
          ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
          sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1) +
            4 * (16 : ℝ) ^ (1 - (d : ℝ)) * Λ * r := by
  have hbounded : BddAbove ((fun z => regularizedDirichletEnergy hu z 16) ''
      ball o 1) := by
    refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ *
      (∫ z in ball o 20, weakEnergyDensity hu z), ?_⟩
    rintro t ⟨z, _hz, rfl⟩
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      norm_regularizedDirichletEnergy_le hu z 16)
  have hbaseline (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ ball o 1) :
      regularizedDirichletEnergy hu z 16 ≤
        sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) :=
    le_csSup hbounded ⟨z, hz, rfl⟩
  obtain ⟨hsource, hpull, hbound, hbuffer⟩ :=
    h.original_source_budget_of_small_ball_meets henergy hbaseline hr hr32 hmeet
  let hv := fun j => ((hu j).compAddSmul x hr.ne').restrict isOpen_ball hpull
  have hstationary : IsDomainStationary hv :=
    (h.compAddSmul x hr.ne').restrict
      (measurableSet_ball.preimage (by fun_prop)) isOpen_ball hpull
  have henergyv : (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
      weakEnergyDensity hv z) ≤ (20 : ℝ) ^ ((d : ℝ) - 2) * Λ := by
    simpa only [hv, weakEnergyDensity_restrict] using hbound
  have hqueries (z : EuclideanSpace ℝ (Fin d))
      (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ball z 16 ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 20 := by
    apply ball_subset_ball'
    have hz0 : dist z 0 < 1 := hz
    linarith only [hz0]
  have hsame : sSup ((fun z => regularizedDirichletEnergy hv z 16) ''
      ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * r)) '' ball x r) := by
    simpa only [hv, smul_zero, add_zero, mul_one, mul_comm r 16] using
      sSup_regularizedDirichletEnergy_restrict_compAddSmul measurableSet_ball hu x hr
        isOpen_ball hpull (0 : EuclideanSpace ℝ (Fin d)) 1
        (by norm_num : (0 : ℝ) < 16) hqueries
  exact ⟨hsource, hpull, hstationary, henergyv, hsame, hsame.le.trans hbuffer⟩

end DeGiorgi
end
