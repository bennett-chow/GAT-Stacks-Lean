/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two volume forms in a common chart.
-/
import AmbientMoment
import RicciFlow.Analysis.Complex.ComplexTopFormIntegral

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := N)

/-- Evaluate the twisted real form at x in the frame of the chart centered
at p. Each complex basis vector is followed by its multiple by i. -/
def interleavedGram (γ : Form E N 2) (p x : N) :
    Matrix (Fin (Module.finrank ℂ E * 2)) (Fin (Module.finrank ℂ E * 2)) ℝ :=
  let b := complexRealBasis (Module.finBasis ℂ E)
  let D := mfderiv II II (chartAt E p).symm (chartAt E p x)
  Matrix.of fun i j => γ x ![D (b i), JJ x (D (b j))]

/-- The ratio of the two real Gram determinants in the same chart gives
the square of the volume ratio for positive forms. The square-root formula
itself also holds when the numerator is degenerate. -/
theorem volume_ratio_chart (γ η : Form E N 2) (p : N) {x : N}
    (hx : x ∈ (chartAt E p).source) :
    volumeRatio γ η x =
      Real.sqrt ((interleavedGram γ p x).det / (interleavedGram η p x).det) := by
  let b := complexRealBasis (Module.finBasis ℂ E)
  let r := finCongr ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)).symm
  have hc : (chartAt E p).MDifferentiable II II := mdifferentiable_chart p
  let D := mfderiv II II (chartAt E p).symm (chartAt E p x)
  let u : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective D.toLinearMap
    (hc.symm.mfderiv_bijective ((chartAt E p).map_source hx))
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace II x) :=
    (b.map u).reindex r
  have hB (i) : B i = D (b (r.symm i)) :=
    ((b.map u).reindex_apply r i).trans (b.map_apply u (r.symm i))
  have hG (A : Form E N 2) :
      (Matrix.of fun i j => A x ![B i, JJ x (B j)]) =
        Matrix.reindex r r (interleavedGram A p x) := by
    ext i j
    rw [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrArg₂ (fun v w : TangentSpace II x => A x ![v, JJ x w]) (hB i) (hB j)
  rw [volume_ratio_basis E N γ η x B, hG γ, hG η, Matrix.det_reindex_self,
    Matrix.det_reindex_self]

end MMPCheck
end
