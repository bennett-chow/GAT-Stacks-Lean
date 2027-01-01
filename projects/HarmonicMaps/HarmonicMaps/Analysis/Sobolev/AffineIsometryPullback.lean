/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import HarmonicMaps.MeasureTheory.AffineIsometry

/-!
# Exact Sobolev pullback by affine isometries

The literal preimage domain and adjoint-transformed original weak gradient
are retained, including dimension zero and arbitrary source sets.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace DeGiorgi

/-- Pull back an actual scalar Sobolev witness by an affine isometry equivalence.
The stored weak gradient is exactly the adjoint of its constant linear part
applied to the original stored gradient at the actual image point. -/
def MemW1pWitness.compAffineIsometryEquiv {d m : ℕ} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : MemW1pWitness p f Ω) (hp : 1 ≤ p)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m)) :
    MemW1pWitness p (fun x => f (e x)) (e ⁻¹' Ω) := by
  have he := e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding Ω
  have hg := e.toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint.comp_memLp'
    (hf.weakGrad_memLp.comp_measurePreserving he)
  refine
    { memLp := hf.memLp.comp_measurePreserving he
      weakGrad := fun x => e.toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint
        (hf.weakGrad (e x))
      weakGrad_component_memLp := fun i => hg.eval_piLp i
      isWeakGrad := ?_ }
  exact hf.isWeakGrad.comp_affineEquiv e.toContinuousAffineEquiv
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      (hf.memLp.locallyIntegrable hp))
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      (hf.weakGrad_memLp.locallyIntegrable hp))

/-- The exact retained affine pullback gradient holds at every point. -/
theorem MemW1pWitness.compAffineIsometryEquiv_weakGrad {d m : ℕ} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : MemW1pWitness p f Ω) (hp : 1 ≤ p)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    (hf.compAffineIsometryEquiv hp e).weakGrad x =
      e.toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint
        (hf.weakGrad (e x)) := rfl

end DeGiorgi
end
