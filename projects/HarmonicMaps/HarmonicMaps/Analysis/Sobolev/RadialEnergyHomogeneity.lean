/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RadialWeakDerivative
import HarmonicMaps.Analysis.Sobolev.BlowupBounds

/-!
# Energy homogeneity of radially invariant Sobolev maps

Dilation invariance and uniqueness of weak derivatives give the degree minus-two
energy-density identity. The Jacobian supplies homogeneity of the energy tests.
No domain stationarity of the map is required.
-/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Dilation invariance of a Sobolev map gives the corresponding energy-test identity
on a ball. The support condition ensures both test integrals use the same local map. -/
theorem integral_weakEnergyDensity_mul_comp_smul_of_ae_invariant
    {R : ℝ} (hR : 0 < R)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (Metric.ball 0 R))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hinv : (fun x => u (r • x)) =ᵐ[volume.restrict (Metric.ball 0 R)] u)
    {φ : E → ℝ} (hφs : tsupport φ ⊆ Metric.ball 0 (r * R)) :
    (∫ x in Metric.ball 0 R, weakEnergyDensity hu x * φ (r • x)) =
      r ^ (2 - (d : ℝ)) * ∫ x in Metric.ball 0 R, weakEnergyDensity hu x * φ x := by
  have hrR : r * R ≤ R := mul_le_of_le_one_left hR.le hr1
  have hpre := ball_subset_blowup_domain (0 : E) (Subset.refl (Metric.ball (0 : E) R)) hr hrR
  let hur (a : Fin n) := ((hu a).compAddSmul 0 hr.ne').restrict Metric.isOpen_ball hpre
  have heq := weakEnergyDensity_ae_eq Metric.isOpen_ball hu hur
    (by simpa only [zero_add] using hinv.symm)
  simp only [hur, weakEnergyDensity_restrict] at heq
  have hpre' : (fun x : E => (0 : E) + r • x) ⁻¹' Metric.ball 0 (r * R) =
      Metric.ball 0 R := by
    simpa only [smul_zero, add_zero] using Metric.preimage_add_smul_ball (0 : E) (0 : E) hr R
  have hscale := integral_comp_add_smul volume (fun x => weakEnergyDensity hu x * φ x)
    (0 : E) hr.ne' (Metric.ball 0 (r * R))
  rw [hpre'] at hscale
  simp only [zero_add, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hr d))] at hscale
  have hrestrict : (∫ x in Metric.ball 0 (r * R), weakEnergyDensity hu x * φ x) =
      ∫ x in Metric.ball 0 R, weakEnergyDensity hu x * φ x := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (Metric.ball_subset_ball hrR)
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx.2 (hφs hs)), mul_zero]
  calc
    _ = r ^ 2 * ∫ x in Metric.ball 0 R, weakEnergyDensity hu (r • x) * φ (r • x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [heq] with x hx
      simp only [hx, weakEnergyDensity_compAddSmul, zero_add, mul_assoc]
    _ = r ^ (2 - (d : ℝ)) * ∫ x in Metric.ball 0 R, weakEnergyDensity hu x * φ x := by
      rw [hscale, hrestrict, Real.rpow_sub hr, Real.rpow_natCast]
      norm_num only [Real.rpow_two]
      ring
end DeGiorgi
