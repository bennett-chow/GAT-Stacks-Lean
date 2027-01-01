import IndexTheory.Geometry.MetricNormalizationFirstJet
import IndexTheory.Connection.LeviCivitaChart
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

/-! # Actual angular derivative and curvature in Euclidean open coordinates -/
noncomputable section
open Bundle Manifold Module Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

/-- On an actual Euclidean open set the tautological derivative is exactly
ordinary differentiation plus the actual Christoffel contraction. -/
theorem tautologicalCovariantDerivative_normalizeAlong_onOpen
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (q : C^∞⟮J,P;𝓘(ℝ,E),U⟯) (V : (p : P) → TangentSpace 𝓘(ℝ,E) (q p))
    (hV : ContMDiff J 𝓘(ℝ,E).tangent ∞
      (fun p => (⟨q p,V p⟩ : TangentBundle 𝓘(ℝ,E) U)))
    (hne : ∀ p, V p ≠ 0) (α : U) (p : P) (X : TangentSpace J p) :
    let u := normalizeAlong g q V hV hne
    let Z : P → E := fun y => (Real.sqrt (g.inner (q y) (V y) (V y)))⁻¹ • V y
    tautologicalCovariantDerivative g (u p) (mfderiv J SModel u p X) =
      mvfderiv J Z p X + chartChristoffelContraction g α
        (mfderiv J 𝓘(ℝ,E) q p X) (Z p) (q p : E) := by
  have hgood : q p ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ,E)) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source,extChartAt_opens_source]
    trivial
  have h := tautologicalCovariantDerivative_normalizeAlong_coord g q V hV hne
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) α) p
    (chartLeviCivitaGoodSet_mem_baseSet hgood) X
  dsimp only at h ⊢
  simp only [symmL_opens_model,continuousLinearMapAt_opens_model] at h
  rw [show leviCivitaConnectionOfMetric g = LeviCivita g from rfl,
    connectionForm_leviCivita_apply g α hgood] at h
  simp only [trivToE,continuousLinearMapAt_opens_model,extChartAt_opens_apply] at h
  exact h

end IndexTheory.AngularForm
