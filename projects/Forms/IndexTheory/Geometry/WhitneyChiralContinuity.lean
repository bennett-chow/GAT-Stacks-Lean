import IndexTheory.Geometry.WhitneyChiralRealization
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Continuity of the Whitney chirality projections -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.A4Geom
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
  (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
private local instance (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

/-- The positive Whitney chirality projection varies continuously with the base point. -/
theorem continuous_projPlusW : Continuous (projPlusW W g o) := by
  rw [continuous_clm_apply]
  intro b
  obtain ⟨Φ, _, hΦ⟩ := Collar.exists_formVec4_projPlusW W g o b
  exact ((W.continuous_formVec 0 Φ.1).prodMk ((W.continuous_formVec 1 Φ.2.1).prodMk
    ((W.continuous_formVec 2 Φ.2.2.1).prodMk ((W.continuous_formVec 3 Φ.2.2.2.1).prodMk
      (W.continuous_formVec 4 Φ.2.2.2.2))))).congr hΦ

/-- The negative Whitney chirality projection varies continuously with the base point. -/
theorem continuous_projMinusW : Continuous (projMinusW W g o) := by
  rw [continuous_clm_apply]
  intro b
  obtain ⟨Φ, _, hΦ⟩ := Collar.exists_formVec4_projMinusW W g o b
  exact ((W.continuous_formVec 0 Φ.1).prodMk ((W.continuous_formVec 1 Φ.2.1).prodMk
    ((W.continuous_formVec 2 Φ.2.2.1).prodMk ((W.continuous_formVec 3 Φ.2.2.2.1).prodMk
      (W.continuous_formVec 4 Φ.2.2.2.2))))).congr hΦ
end IndexTheory.A4Geom
