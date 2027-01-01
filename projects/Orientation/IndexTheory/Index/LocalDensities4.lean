import IndexTheory.Index.MovingFrames4

/-!
# The two four-form polynomials on the common curvature input

These definitions use actual upstream smooth differential forms. `c₁` is a
supplied real two-form; showing that it is the curvature representative of an
actual determinant line bundle is a separate geometric obligation. No analytic
index or topological characteristic class is defined by these polynomials.
-/

namespace IndexTheory.Index

noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The degree-four L-polynomial, on a matrix of actual curvature forms. -/
def signatureDensityForm4 (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) :
    DifferentialForm I M 4 :=
  (1 / 3 : ℝ) • pontryaginForm4 Ω

/-- The degree-four A-hat polynomial, with the same Pontryagin convention. -/
def aHatDensityForm4 (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) :
    DifferentialForm I M 4 :=
  (-1 / 24 : ℝ) • pontryaginForm4 Ω

/-- The degree-four spin-c polynomial `c₁ ∧ c₁ / 8 - p₁ / 24`. -/
def spinCDensityForm4 (c₁ : DifferentialForm I M 2)
    (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) : DifferentialForm I M 4 :=
  (1 / 8 : ℝ) • wedge c₁ c₁ + aHatDensityForm4 Ω

/-- Shared pointwise form identity; its integrated index interpretation requires
the two geometric index formulas and the Chern-Weil comparison. -/
theorem eight_spinCDensityForm4 (c₁ : DifferentialForm I M 2)
    (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) :
    (8 : ℝ) • spinCDensityForm4 c₁ Ω = wedge c₁ c₁ - signatureDensityForm4 Ω := by
  simp only [spinCDensityForm4, aHatDensityForm4, signatureDensityForm4]
  module

theorem signatureDensityForm4_eq_of_pointwise_conjugate
    (Ω Ξ : Fin 4 → Fin 4 → DifferentialForm I M 2)
    (P Q : M → Matrix (Fin 4) (Fin 4) ℝ)
    (hPQ : ∀ x, P x * Q x = 1)
    (htrans : ∀ x, (fun i j => Ξ i j x) =
      scalarMatrixLeft (Q x) (scalarMatrixRight (fun i j => Ω i j x) (P x))) :
    signatureDensityForm4 Ξ = signatureDensityForm4 Ω := by
  unfold signatureDensityForm4
  rw [pontryaginForm4_eq_of_pointwise_conjugate Ω Ξ P Q hPQ htrans]

/-- Curvature conjugation invariance with a fixed determinant-curvature form.
The determinant connection's own transition law is a separate construction. -/
theorem spinCDensityForm4_eq_of_pointwise_conjugate
    (c₁ : DifferentialForm I M 2)
    (Ω Ξ : Fin 4 → Fin 4 → DifferentialForm I M 2)
    (P Q : M → Matrix (Fin 4) (Fin 4) ℝ)
    (hPQ : ∀ x, P x * Q x = 1)
    (htrans : ∀ x, (fun i j => Ξ i j x) =
      scalarMatrixLeft (Q x) (scalarMatrixRight (fun i j => Ω i j x) (P x))) :
    spinCDensityForm4 c₁ Ξ = spinCDensityForm4 c₁ Ω := by
  unfold spinCDensityForm4 aHatDensityForm4
  rw [pontryaginForm4_eq_of_pointwise_conjugate Ω Ξ P Q hPQ htrans]

end
end IndexTheory.Index
