/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Weak identities against products of smooth test functions

Shared by flat-interface pasting and codimension-two removal. Extracted with
unchanged proof from the former private pasting helper.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Expand the actual weak-gradient identity against a product of a smooth
compact test and a smooth cutoff. All three integrals are justified by the
supplied Sobolev witness and the actual compact support. -/
theorem MemW1pWitness.integral_mul_smooth_cutoff
    {Ω : Set E} {u φ η : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (i : Fin d) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hs : tsupport (fun x => φ x * η x) ⊆ Ω) :
    (∫ x in Ω, u x * φ x * fderiv ℝ η x (EuclideanSpace.single i 1)) =
      -(∫ x in Ω, hu.weakGrad x i * φ x * η x) -
        ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) * η x := by
  let ei : E := EuclideanSpace.single i 1
  have huL := hu.memLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hφdc : Continuous (fun x : E => fderiv ℝ φ x ei) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hηdc : Continuous (fun x : E => fderiv ℝ η x ei) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI : IntegrableOn (fun x => u x * fderiv ℝ φ x ei * η x) Ω := by
    have hh := huL.integrable_smul_right_of_hasCompactSupport
      (hφdc.mul hη.continuous) (hφc.fderiv_apply (𝕜 := ℝ) ei).mul_right
    simpa only [IntegrableOn, smul_eq_mul, Pi.mul_apply, mul_assoc] using hh
  have hJ : IntegrableOn (fun x => u x * φ x * fderiv ℝ η x ei) Ω := by
    have hh := huL.integrable_smul_right_of_hasCompactSupport
      (hφ.continuous.mul hηdc) hφc.mul_right
    simpa only [IntegrableOn, smul_eq_mul, Pi.mul_apply, mul_assoc] using hh
  have hd (x : E) :
      fderiv ℝ (fun y => φ y * η y) x ei =
        fderiv ℝ φ x ei * η x + φ x * fderiv ℝ η x ei := by
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x)
      (hη.differentiable (by simp) x)]
    simp only [add_apply, smul_apply,
      smul_eq_mul]
    ring
  have h := hu.isWeakGrad i (fun x => φ x * η x) (hφ.mul hη) hφc.mul_right hs
  have heq : (fun x => u x * fderiv ℝ (fun y => φ y * η y) x ei) =
      (fun x => u x * fderiv ℝ φ x ei * η x + u x * φ x * fderiv ℝ η x ei) := by
    funext x
    rw [hd]
    ring
  change (∫ x in Ω, u x * fderiv ℝ (fun y => φ y * η y) x ei) = _ at h
  rw [heq, integral_add hI hJ] at h
  have hr : (fun x => hu.weakGrad x i * (φ x * η x)) =
      (fun x => hu.weakGrad x i * φ x * η x) := by
    funext x
    ring
  rw [hr] at h
  change (∫ x in Ω, u x * φ x * fderiv ℝ η x ei) = _
  linarith only [h]

end DeGiorgi
end
