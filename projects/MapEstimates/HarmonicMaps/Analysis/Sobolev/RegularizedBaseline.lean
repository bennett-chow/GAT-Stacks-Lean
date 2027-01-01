/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.BlowupSourceBudget
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergyCenter
import HarmonicMaps.Analysis.Sobolev.StationarityScaling

/-!
# Rebasing actual inner-ball energies against their actual parent

The original map's regularized energy is preserved on retained query balls.
A fine inner radius absorbs its center-translation error into a local gap.
No local covering producer or cumulative decrement is assumed.

Source: Chow--Jiang--Naber, Chapter9, working v65,
`l:annular_decomp:cumulative_baseline_conditional`.
-/

open MeasureTheory Set Metric
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The baseline of an inner ball meeting a parent is bounded by the actual
parent baseline plus a relative-radius error. The parent energy is the actual
energy of the original map's blow-up; no new energy functional is introduced. -/
theorem IsDomainStationary.local_baseline_le_parent_add_error
    (hΩ : MeasurableSet Ω) {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (p : E) {R : ℝ} (hR : 0 < R)
    (hsource : ball p (20 * R) ⊆ Ω) {B : ℝ}
    (henergy : (∫ z in ball (0 : E) 20,
      weakEnergyDensity (fun j => (hu j).compAddSmul p hR.ne') z) ≤ B)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 32)
    (hmeet : (ball x r ∩ ball p R).Nonempty) :
    sSup ((fun z => regularizedDirichletEnergy hu z (16 * r)) '' ball x r) ≤
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) +
        4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B * (r / R) := by
  have hpull : ball (0 : E) 20 ⊆ (fun z => p + R • z) ⁻¹' Ω :=
    ball_subset_blowup_domain p hsource hR (by rw [mul_comm])
  let hv := fun j => ((hu j).compAddSmul p hR.ne').restrict isOpen_ball hpull
  have hvstat : IsDomainStationary hv :=
    (h.compAddSmul p hR.ne').restrict (hΩ.preimage (by fun_prop)) isOpen_ball hpull
  have hvenergy : (∫ z in ball (0 : E) 20, weakEnergyDensity hv z) ≤ B := by
    simpa only [hv, weakEnergyDensity_restrict] using henergy
  let M := sSup ((fun z => regularizedDirichletEnergy hv z 16) '' ball (0 : E) 1)
  have hb : BddAbove ((fun z => regularizedDirichletEnergy hv z 16) ''
      ball (0 : E) 1) := by
    refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ *
      (∫ z in ball (0 : E) 20, weakEnergyDensity hv z), ?_⟩
    rintro t ⟨z, _, rfl⟩
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      norm_regularizedDirichletEnergy_le hv z 16)
  have hM (z : E) (hz : z ∈ ball (0 : E) 1) :
      regularizedDirichletEnergy hv z 16 ≤ M :=
    le_csSup hb ⟨z, hz, rfl⟩
  let a : E := R⁻¹ • (x - p)
  let ρ : ℝ := r / R
  have hρ : 0 < ρ := div_pos hr hR
  have hρ32 : ρ ≤ 1 / 32 := by
    apply (div_le_iff₀ hR).mpr
    linarith only [hrR]
  have hRρ : R * ρ = r := by dsimp only [ρ]; field_simp
  have ha : p + R • a = x := by
    dsimp only [a]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have hmeet' : (ball a ρ ∩ ball (0 : E) 1).Nonempty := by
    obtain ⟨z, hzx, hzp⟩ := hmeet
    let w : E := R⁻¹ • (z - p)
    have hw : p + R • w = z := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      abel
    refine ⟨w, ?_, ?_⟩
    · rw [← Metric.preimage_add_smul_ball p a hR ρ]
      change p + R • w ∈ ball (p + R • a) (R * ρ)
      simpa only [hw, ha, hRρ] using hzx
    · rw [← Metric.preimage_add_smul_ball p (0 : E) hR 1]
      change p + R • w ∈ ball (p + R • (0 : E)) (R * 1)
      simpa only [hw, smul_zero, add_zero, mul_one] using hzp
  obtain ⟨hinner, _, _, hbound⟩ :=
    hvstat.original_source_budget_of_small_ball_meets hvenergy hM hρ hρ32 hmeet'
  have hparent : M =
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) := by
    have hq (z : E) (hz : z ∈ ball (0 : E) 1) :
        ball z 16 ⊆ ball (0 : E) 20 := by
      apply ball_subset_ball'
      have hz0 : dist z 0 < 1 := hz
      linarith only [hz0]
    simpa only [M, hv, smul_zero, add_zero, mul_one, mul_comm R 16] using
      sSup_regularizedDirichletEnergy_restrict_compAddSmul hΩ hu p hR isOpen_ball
        hpull (0 : E) 1 (by norm_num : (0 : ℝ) < 16) hq
  have hqueries (z : E) (hz : z ∈ ball a ρ) :
      ball z (16 * ρ) ⊆ ball (0 : E) 20 := by
    apply Set.Subset.trans (b := ball a (20 * ρ)) _ hinner
    apply ball_subset_ball'
    have hza : dist z a < ρ := hz
    linarith only [hza, hρ]
  have hscale : R * (16 * ρ) = 16 * r := by
    calc
      R * (16 * ρ) = 16 * (R * ρ) := by ring
      _ = 16 * r := by rw [hRρ]
  have hinnerEq :
      sSup ((fun z => regularizedDirichletEnergy hv z (16 * ρ)) '' ball a ρ) =
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * r)) '' ball x r) := by
    simpa only [hv, ha, hRρ, hscale] using
      sSup_regularizedDirichletEnergy_restrict_compAddSmul hΩ hu p hR isOpen_ball
        hpull a ρ (mul_pos (by norm_num : (0 : ℝ) < 16) hρ) hqueries
  rw [hinnerEq, hparent] at hbound
  exact hbound

/-- A local E-gap produces a strict decrement from the actual coarser parent
baseline after the relative inner radius is chosen. The retained query margin
also forces radius contraction and a full source for the next parent; no
cumulative gap or source inclusion for the new child is assumed. -/
theorem IsDomainStationary.parent_baseline_gap_and_child_source
    (hΩ : MeasurableSet Ω) {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (p : E) {R : ℝ} (hR : 0 < R)
    (hsource : ball p (20 * R) ⊆ Ω) {B ξ ξ₀ : ℝ}
    (henergy : (∫ z in ball (0 : E) 20,
      weakEnergyDensity (fun j => (hu j).compAddSmul p hR.ne') z) ≤ B)
    {x : E} {r : ℝ} (hr : 0 < r)
    (hsize : r / R ≤ min (1 / 64)
      (ξ / (2 * (4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B + 1))))
    (hmeet : (ball x r ∩ ball p R).Nonempty)
    {y : E} {s : ℝ} (hs : 0 < s)
    (hquery : dist y x + 17 * s ≤ 20 * r) (hξ : ξ ≤ ξ₀)
    (hgap : sSup ((fun z => regularizedDirichletEnergy hu z (16 * s)) '' ball y s) <
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * r)) '' ball x r) - ξ₀) :
    0 < s ∧ s ≤ R / 32 ∧ ball y (20 * s) ⊆ ball p (2 * R) ∧
      ball y (20 * s) ⊆ Ω ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * s)) '' ball y s) <
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) - ξ / 2 := by
  have hr64 : r ≤ R / 64 := by
    have hh := (div_le_iff₀ hR).mp (hsize.trans (min_le_left _ _))
    linarith only [hh]
  have hr32 : r ≤ R / 32 := by linarith only [hr64, hR]
  have hrebase := h.local_baseline_le_parent_add_error hΩ p hR hsource henergy hr hr32 hmeet
  have hB : 0 ≤ B :=
    (integral_nonneg (weakEnergyDensity_nonneg
      (fun j => (hu j).compAddSmul p hR.ne'))).trans henergy
  have hK : 0 ≤ 4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) hB
  have hρ : 0 ≤ r / R := (div_pos hr hR).le
  have herror : 4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B * (r / R) ≤ ξ / 2 := by
    have hden : 0 < 2 * (4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B + 1) := by positivity
    have hh := (le_div_iff₀ hden).mp (hsize.trans (min_le_right _ _))
    nlinarith only [hh, hρ]
  have hsr : s ≤ 2 * r := by
    have hd := dist_nonneg (x := y) (y := x)
    linarith only [hquery, hd, hr]
  have hchild : ball y (20 * s) ⊆ ball p (2 * R) := by
    obtain ⟨z, hzx, hzp⟩ := hmeet
    have hxp : dist x p < R + r := by
      have hzx' : dist x z < r := by simpa only [mem_ball, dist_comm] using hzx
      have hzp' : dist z p < R := hzp
      have ht := dist_triangle x z p
      linarith only [ht, hzx', hzp']
    apply ball_subset_ball'
    have ht := dist_triangle y x p
    linarith only [ht, hxp, hquery, hsr, hr64, hR]
  refine ⟨hs, by linarith only [hsr, hr64], hchild, ?_, ?_⟩
  · exact hchild.trans ((ball_subset_ball (by linarith only [hR])).trans hsource)
  · linarith only [hgap, hrebase, herror, hξ]

end DeGiorgi
