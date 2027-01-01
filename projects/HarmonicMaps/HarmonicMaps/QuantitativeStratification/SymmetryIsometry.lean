/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.Analysis.Sobolev.TangentialEnergyIsometry
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exact orthogonal covariance of the manuscript symmetry score

The actual witness, plane and center transform together, with unchanged radius.
This is one-center frame covariance, not a nonlinear change of center.
-/
open Set Metric MeasureTheory Module
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Exact covariance of both terms of the manuscript score, with unchanged
radius and tolerance and the correctly transported plane and center. -/
theorem weakSymmetryEnergy_compLinearIsometryEquiv
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (Q : E ≃ₗᵢ[ℝ] E) (P : Submodule ℝ E) (a : E) (r : ℝ) :
    weakSymmetryEnergy (fun j => (hu j).compLinearIsometryEquiv (by norm_num) Q) P a r =
      weakSymmetryEnergy hu (P.map Q.toLinearEquiv.toLinearMap) (Q a) r := by
  let P' := P.map Q.toLinearEquiv.toLinearMap
  let f : E → ℝ := fun z => r ^ 2 * weakTangentialEnergyDensity hu P' z +
    ‖weakDifferential hu z (P'ᗮ.starProjection (z - Q a))‖ ^ 2
  have hproj (z : E) : Q (Pᗮ.starProjection (z - a)) =
      P'ᗮ.starProjection (Q z - Q a) := by
    have hh := Q.toLinearIsometry.map_starProjection Pᗮ (z - a)
    change Q (Pᗮ.starProjection (z - a)) =
      (Pᗮ.map Q.toLinearEquiv.toLinearMap).starProjection (Q (z - a)) at hh
    simpa only [Submodule.map_orthogonal_equiv, map_sub] using hh
  have hpair (z : E) : r ^ 2 * weakTangentialEnergyDensity
      (fun j => (hu j).compLinearIsometryEquiv (by norm_num) Q) P z +
      ‖weakDifferential (fun j => (hu j).compLinearIsometryEquiv (by norm_num) Q) z
        (Pᗮ.starProjection (z - a))‖ ^ 2 = f (Q z) := by
    rw [weakTangentialEnergyDensity_compLinearIsometryEquiv,
      weakDifferential_compLinearIsometryEquiv, hproj]
  have hball : Q ⁻¹' ball (Q a) r = ball a r := by
    ext z
    simp only [mem_preimage, mem_ball, Q.dist_map]
  have hvol : volume.real (ball a r) = volume.real (ball (Q a) r) := by
    rw [← hball, measureReal_def, measureReal_def,
      Q.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet]
  have hint : (∫ z in ball a r, f (Q z)) = ∫ z in ball (Q a) r, f z := by
    rw [← hball]
    exact Q.measurePreserving.setIntegral_preimage_emb Q.toHomeomorph.measurableEmbedding f _
  unfold weakSymmetryEnergy
  simp_rw [hpair]
  rw [setAverage_eq, setAverage_eq, hvol, hint]

/-- Actual quantitative symmetry is invariant under an orthogonal change of
coordinates, including admissible-ball containment and the plane dimension. -/
theorem isQuantitativelySymmetric_compLinearIsometryEquiv_iff
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (Q : E ≃ₗᵢ[ℝ] E) (k : ℕ) (ε : ℝ) (a : E) (r : ℝ) :
    IsQuantitativelySymmetric
        (fun j => (hu j).compLinearIsometryEquiv (by norm_num) Q) k ε a r ↔
      IsQuantitativelySymmetric hu k ε (Q a) r := by
  have hball : ball a r ⊆ Q ⁻¹' Ω ↔ ball (Q a) r ⊆ Ω := by
    have hpre : Q ⁻¹' ball (Q a) r = ball a r := by
      ext z
      simp only [mem_preimage, mem_ball, Q.dist_map]
    rw [← hpre]
    exact Q.surjective.preimage_subset_preimage_iff
  have hdim (P : Submodule ℝ E) :
      finrank ℝ (P.map Q.toLinearEquiv.toLinearMap) = finrank ℝ P :=
    (Q.submoduleMap P).toLinearEquiv.finrank_eq.symm
  constructor
  · rintro ⟨hr, hb, P, hP, hs⟩
    refine ⟨hr, hball.mp hb, P.map Q.toLinearEquiv.toLinearMap,
      (hdim P).trans hP, ?_⟩
    rwa [← weakSymmetryEnergy_compLinearIsometryEquiv hu Q P a r]
  · rintro ⟨hr, hb, P, hP, hs⟩
    obtain ⟨L, hL⟩ := (Submodule.orderIsoMapComap Q.toLinearEquiv).surjective P
    change L.map Q.toLinearEquiv.toLinearMap = P at hL
    refine ⟨hr, hball.mpr hb, L, ?_, ?_⟩
    · rw [← hdim L, hL]
      exact hP
    · rwa [weakSymmetryEnergy_compLinearIsometryEquiv hu Q L a r, hL]

end DeGiorgi
end
