import Continuation.SignatureChartEllipticity.All
import IndexTheory.Donaldson.Model4

/-! Uniform ellipticity in standard Euclidean directions for an actual four-manifold chart. -/
noncomputable section
open Bundle Set TopologicalSpace Matrix TauCeti.PDE Smoothability IndexTheory.Donaldson
open DifferentialGeometry
open scoped Manifold ContDiff Matrix
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (a : M) {Ω : Opens Model4}
    (ht : (Ω : Set Model4) ⊆ (extChartAt I a).target) {K : Set Model4}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ l L : ℝ, UniformlyEllipticOn K
      (fun y => basisEnergyMatrix (Module.finBasis ℝ Model4) (weightedInverseChartMetric g a y))
      l L := by
  exact exists_uniformlyEllipticOn_weightedInverseChartMetric g a ht hK hKΩ
    (basisDirectionMatrix (Module.finBasis ℝ Model4)) (basisDirectionMatrix_mulVec_injective _)
