/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularStopping
import HarmonicMaps.QuantitativeStratification.EnergySymmetry

/-!
# Buffered centers at positive subcap stopping endpoints

The center is chosen at a slightly larger genuine radius;
the upper regularized drop controls its loss of energy at the original radius.
This asserts neither infimum attainment nor a good witness at the endpoint.

Source: Chow--Jiang--Naber, working v45, Chapter9.tex,
`l:annular_decomp:buffered_center`.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- At a positive subcap stopping endpoint there is a buffered center with
persistent symmetry and an explicit energy loss. The strict center margin is
three quarters of the queried radius, not the original half-radius witness. -/
theorem IsDomainStationary.exists_annular_center_of_stoppingRadius_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {k : ℕ} {δ ε Λ R r : ℝ} {x : E}
    (hD : ∀ z ∈ D, Metric.ball z R ⊆ Ω)
    (hr : 0 < r) (hrR : r < R)
    (hcr : annularStoppingRadius hu D k δ ε Λ R x ≤ r) :
    ∃ z ∈ D, dist z x < 3 * r / 4 ∧
      (∀ σ : ℝ, 3 * r / 4 ≤ σ → Metric.ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ) ∧
      Λ - (1 + (8 * volume.real (Metric.ball (0 : E) 1) / (d : ℝ)) *
        (((3 : ℝ) / 2) ^ d - 1)) * δ ≤ regularizedDirichletEnergy hu z r := by
  let q := min (3 * r / 2) ((r + R) / 2)
  have hrq : r < q := by
    dsimp only [q]
    exact lt_min (by linarith) (by linarith)
  have hqR : q < R := (min_le_right _ _).trans_lt (by linarith)
  have hqbound : q ≤ 3 * r / 2 := min_le_left _ _
  have hq : 0 < q := hr.trans hrq
  obtain ⟨z, hz, hzx, hwindow, henergy⟩ :=
    h.exists_annular_witness_of_stoppingRadius_lt hΩ hΩb hD
      k δ ε Λ (hcr.trans_lt hrq) hqR.le
  have hqball : Metric.ball z q ⊆ Ω :=
    (Metric.ball_subset_ball hqR.le).trans (hD z hz)
  obtain ⟨_, _, P, _, hP⟩ := (hwindow q (by linarith) hqball).1
  have hδ : 0 < δ := (weakSymmetryEnergy_nonneg hu P z q).trans_lt hP
  have hdrop := h.regularizedDirichletEnergy_sub_le_symmetry
    hd hΩ hΩb P z hr hrq.le hqball hP.le
  have hratio : q / r ≤ 3 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  have hp : (q / r) ^ d ≤ ((3 : ℝ) / 2) ^ d :=
    pow_le_pow_left₀ (by positivity) hratio d
  have hcoeff : 0 ≤ 8 * volume.real (Metric.ball (0 : E) 1) / (d : ℝ) := by
    positivity
  have herror := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hp 1) hcoeff) hδ.le
  refine ⟨z, hz, hzx.trans_le (by linarith), ?_, ?_⟩
  · intro σ hσ hσball
    exact hwindow σ (by linarith) hσball
  · have hh := hdrop.trans herror
    linarith

end DeGiorgi
