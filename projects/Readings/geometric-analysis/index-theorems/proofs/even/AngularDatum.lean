import UnitArea
import SectionLocalization
import IndexTheory.Geometry.AngularFiberIntegral

/-! A transgression with the normalized fiber restriction. The exterior
derivative and fiber conditions are the two local calculations in Chern's proof. -/
noncomputable section
open Bundle Manifold Module Metric
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
namespace IndexTheory.EvenRank
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SM" => 𝓘(ℝ, Fin (finrank ℝ (EN × EN) - finrank ℝ ℝ) → ℝ)
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]
  [T2Space M]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- A normalized angular form together with the base form it transgresses.
The fiber condition compares differential forms, not just their integrals. -/
structure AngularDatum (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (o : ManifoldOrientation (𝓡 (n+1)) M (n+1)) where
  baseForm : DifferentialForm (𝓡 (n+1)) M (n+1)
  angular : DifferentialForm SM (MetricUnitTangent g) n
  transgression : DifferentialForm.exteriorDerivative angular =
    -DifferentialForm.pullback (projection g) (projection g).contMDiff baseForm
  fiber : ∀ (x : M) (b : Basis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0),
    b.orientation = o.orientation x →
    DifferentialForm.pullback (fiberParametrizationOfBasis g x b hb)
      (fiberParametrizationOfBasis g x b hb).contMDiff angular =
      (1 / sphereArea n) • DifferentialForm.pullback
        (Subtype.val : sphere (0 : EN) 1 → EN) contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet)

end IndexTheory.EvenRank
