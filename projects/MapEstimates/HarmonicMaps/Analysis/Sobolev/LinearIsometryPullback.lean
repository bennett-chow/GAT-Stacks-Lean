/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.AffineIsometryPullback

/-!
# Sobolev pullback by a linear isometry

The unchanged linear interface is the zero-translation specialization of the
affine primary, with the same pointwise adjoint gradient.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace DeGiorgi

/-- Pull back a scalar Sobolev witness by an actual linear isometry equivalence. -/
def MemW1pWitness.compLinearIsometryEquiv {m : ℕ} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : MemW1pWitness p f Ω) (hp : 1 ≤ p)
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    MemW1pWitness p (fun x => f (e x)) (e ⁻¹' Ω) :=
  hf.compAffineIsometryEquiv hp e.toAffineIsometryEquiv

/-- The stored gradient is the actual adjoint pullback, at every point. -/
theorem MemW1pWitness.compLinearIsometryEquiv_weakGrad {m : ℕ} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : MemW1pWitness p f Ω) (hp : 1 ≤ p)
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    (hf.compLinearIsometryEquiv hp e).weakGrad x =
      e.toContinuousLinearEquiv.toContinuousLinearMap.adjoint (hf.weakGrad (e x)) := rfl

end DeGiorgi
end
