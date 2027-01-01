/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy

/-!
# Tangential energy of actual weak differentials

The plane energy is the squared Hilbert--Schmidt norm of the differential
restricted to that plane. Its basis formula, nonnegativity, directional bound,
and integrability depend only on the actual Sobolev witnesses.

-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The squared Hilbert--Schmidt norm of the differential restricted to a plane. -/
def weakTangentialEnergyDensity (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (x : E) : ℝ :=
  ((weakDifferential hu x).comp L.subtypeL).hilbertSchmidtInner
    ((weakDifferential hu x).comp L.subtypeL)

theorem weakTangentialEnergyDensity_eq_sum
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L) (x : E) :
    weakTangentialEnergyDensity hu L x = ∑ i, ‖weakDifferential hu x (b i)‖ ^ 2 := by
  simp only [weakTangentialEnergyDensity, ContinuousLinearMap.hilbertSchmidtInner_eq_sum b,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, real_inner_self_eq_norm_sq]

theorem weakTangentialEnergyDensity_nonneg
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (L : Submodule ℝ E) (x : E) :
    0 ≤ weakTangentialEnergyDensity hu L x :=
  ContinuousLinearMap.hilbertSchmidtInner_self_nonneg _

/-- A direction in a plane is controlled by the plane's actual tangential energy density. -/
theorem norm_weakDifferential_apply_sq_le_tangentialEnergyDensity
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (x : E) {v : E} (hv : v ∈ L) :
    ‖weakDifferential hu x v‖ ^ 2 ≤ weakTangentialEnergyDensity hu L x * ‖v‖ ^ 2 := by
  simpa only [L.starProjection_eq_self_iff.mpr hv, weakTangentialEnergyDensity] using
    (weakDifferential hu x).norm_apply_starProjection_sq_le L v

theorem integrable_weakTangentialEnergyDensity
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (L : Submodule ℝ E) :
    IntegrableOn (weakTangentialEnergyDensity hu L) Ω := by
  change Integrable (fun x => weakTangentialEnergyDensity hu L x) (volume.restrict Ω)
  simp_rw [weakTangentialEnergyDensity_eq_sum hu L (stdOrthonormalBasis ℝ L)]
  exact integrable_finsetSum _ fun i _ => (memLp_weakDifferential_apply hu _).norm.integrable_sq

end DeGiorgi

end

open Set Metric MeasureTheory Module
open scoped BigOperators NNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Integrating the actual tangential Hilbert--Schmidt energy on a frame span
is exactly the sum of the frame's directional energies on the same ball. -/
theorem integral_weakTangentialEnergyDensity_span_eq_frame_sum
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (a : E) (r : ℝ) (hball : ball a r ⊆ Ω)
    {l : ℕ} (w : Fin l → E) (hw : Orthonormal ℝ w) :
    (∫ y in ball a r,
      weakTangentialEnergyDensity hu (Submodule.span ℝ (range w)) y) =
      ∑ i, ∫ y in ball a r, ‖weakDifferential hu y (w i)‖ ^ 2 := by
  classical
  have hbw : Orthonormal ℝ (Module.Basis.span hw.linearIndependent) := by
    convert orthonormal_span hw using 1
    funext i
    exact Subtype.ext (Module.Basis.coe_span_apply hw.linearIndependent i)
  let b := (Module.Basis.span hw.linearIndependent).toOrthonormalBasis hbw
  have hb (i : Fin l) : (b i : E) = w i := by
    simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.span_apply]
  simp_rw [weakTangentialEnergyDensity_eq_sum hu _ b, hb]
  rw [integral_finsetSum]
  intro i _
  exact ((memLp_weakDifferential_apply hu (w i)).mono_measure
    (Measure.restrict_mono hball le_rfl)).norm.integrable_sq

end DeGiorgi
end
