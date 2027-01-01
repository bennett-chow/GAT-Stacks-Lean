/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DomainStationarity
import HarmonicMaps.MeasureTheory.Affine
/-!
# Affine invariance of weak domain stationarity

Translation and every nonzero scalar dilation preserve the distributional
stress-energy identity. The proof transports smooth compactly supported test
fields and applies the exact affine change of variables. It does not use a
classical derivative of the Sobolev map.
-/

open MeasureTheory Set Filter
open scoped ContDiff
open DifferentialGeometry.Analysis.Calculus
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
/-- Weak domain stationarity is preserved by nonzero affine scalar rescaling. -/
theorem IsDomainStationary.compAddSmul
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (b : E) {r : ℝ} (hr : r ≠ 0) :
    IsDomainStationary (fun a => (hu a).compAddSmul b hr) := by
  intro X hX hXc hXs
  let Y : E → E := fun z => X (r⁻¹ • (z - b))
  have hY : ContDiff ℝ ∞ Y := contDiff_comp_affine_inverse b r hX
  have hYc : HasCompactSupport Y := hasCompactSupport_comp_affine_inverse b hr hXc
  have hYs : tsupport Y ⊆ Ω := tsupport_comp_affine_inverse_subset_of_preimage b hr hXs
  let f : E → ℝ := fun z => ∑ i : Fin d, ∑ j : Fin d,
    weakStressEnergy hu z i j * (fderiv ℝ Y z (EuclideanSpace.single i 1)) j
  have hsource : (∫ z in Ω, f z) = 0 := h Y hY hYc hYs
  have htransport : (∫ x in (fun y => b + r • y) ⁻¹' Ω, f (b + r • x)) = 0 := by
    rw [integral_comp_add_smul volume f b hr Ω, hsource, smul_zero]
  have hD (x : E) (i : Fin d) :
      fderiv ℝ Y (b + r • x) (EuclideanSpace.single i 1) =
        r⁻¹ • fderiv ℝ X x (EuclideanSpace.single i 1) :=
    fderiv_comp_affine_inverse_at_image b hr ((hX.differentiable (by simp)) x) _
  have hpair (x : E) : (∑ i : Fin d, ∑ j : Fin d,
      weakStressEnergy (fun a => (hu a).compAddSmul b hr) x i j *
        (fderiv ℝ X x (EuclideanSpace.single i 1)) j) = r ^ 3 * f (b + r • x) := by
    simp only [weakStressEnergy_compAddSmul, f, Finset.mul_sum, hD, PiLp.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  simp_rw [hpair]
  rw [integral_const_mul, htransport, mul_zero]
end DeGiorgi
