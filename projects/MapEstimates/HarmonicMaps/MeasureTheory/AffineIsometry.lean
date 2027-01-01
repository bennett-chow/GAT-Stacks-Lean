/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Affine isometries preserve Euclidean volume
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace AffineIsometryEquiv

/-- An affine isometry equivalence preserves the canonical volumes on finite
real inner-product spaces, including dimension zero. -/
theorem measurePreserving {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᵃⁱ[ℝ] F) : MeasurePreserving e volume volume := by
  have h := (measurePreserving_add_right (volume : Measure F) (e 0)).comp
    e.linearIsometryEquiv.measurePreserving
  change MeasurePreserving (fun x : E => e.linearIsometryEquiv x + e 0)
    volume volume at h
  have heq : (fun x : E => e.linearIsometryEquiv x + e 0) = e := by
    funext x
    simpa only [vadd_eq_add, add_zero] using (e.map_vadd (0 : E) x).symm
  simpa only [heq] using h

end AffineIsometryEquiv
end
