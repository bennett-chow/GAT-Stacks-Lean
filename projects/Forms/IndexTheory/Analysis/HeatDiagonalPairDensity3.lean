import IndexTheory.Analysis.HeatDiagonalEvenSig3
import IndexTheory.Geometry.WhitneyFormSection

/-!
# The heat diagonal of `B` in the `pairDensity` form

`exists_evenSig_pairDensity_le3` restates `exists_evenSig_heatDiag_le3` with the pointwise
density `pairDensity g φ y = |f(y)|² + |ω(y)|²` (exterior metric in both degrees) and the
exponent written `-(3/2)`, the shape of the collar files' heat-diagonal hypothesis
(`HeatDiagonalBound h oY D (3/2)`).
-/

noncomputable section

open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory

namespace HeatDiag

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Heat-diagonal bound for `B` with `pairDensity`.** -/
theorem exists_evenSig_pairDensity_le3 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 3) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y : M,
      Summable (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
        pairDensity g (evenSigForm g o i) y) ∧
      ∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) * pairDensity g (evenSigForm g o i) y ≤
        D * t ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_evenSig_heatDiag_le3 g o
  refine ⟨C, hC, fun t ht ht1 y => ?_⟩
  obtain ⟨hs, hb⟩ := h t ht ht1 y
  have hfun : (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
      pairDensity g (evenSigForm g o i) y) =
      fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
        (DifferentialForm.toFunction (evenSigForm g o i).1 y ^ 2 +
          metricExteriorInnerAt g y ((evenSigForm g o i).2 y) ((evenSigForm g o i).2 y)) := by
    funext i
    rw [pairDensity, metricExteriorInnerAt_zeroForm3 g o]
    ring
  rw [hfun, show -(3 / 2 : ℝ) = -(3 : ℝ) / 2 by norm_num]
  exact ⟨hs.summable, hb⟩

end HeatDiag

end IndexTheory

end
