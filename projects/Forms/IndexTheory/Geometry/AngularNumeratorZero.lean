import IndexTheory.Tensor.ContractionAlongLinearMap
import IndexTheory.Geometry.UnitSphereConnectionFiber
import IndexTheory.Integration.MetricVolumeForm
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # The first intrinsic angular numerator in dimension four

The coefficient six is the alternating sum of the three remaining one-form
slots in the blueprint's epsilon expression. The vector and one-form here are
the actual tautological section and its Levi–Civita covariant derivative.
-/

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- The global smooth first angular numerator `Φ₀ = 6 vol_g(u, θ, θ, θ)`. -/
def zeroNumerator (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    DifferentialForm SModel (MetricUnitTangent g) 3 := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  exact (6 : ℝ) • DifferentialForm.contractionAlongLinearMap
    (projection g) (tautologicalSection g) (tautologicalCovariantDerivative g)
    (metricVolumeForm g o)

theorem zeroNumerator_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : MetricUnitTangent g)
    (X : Fin 3 → TangentSpace SModel p) :
    zeroNumerator g o p X = 6 * metricVolumeFormAt g o (base p)
      (Matrix.vecCons (vec p) (fun i => tautologicalCovariantDerivative g p (X i))) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  change (6 : ℝ) * metricVolumeForm g o (base p)
    (Matrix.vecCons (vec p) (fun i => tautologicalCovariantDerivative g p (X i))) = _
  rw [metricVolumeForm_apply]

/-- Reversing the supplied orientation reverses the actual numerator. -/
theorem zeroNumerator_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    zeroNumerator g o.opposite = -zeroNumerator g o := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousAlternatingMap.ext
  intro X
  rw [zeroNumerator_apply, metricVolumeFormAt_opposite]
  change 6 * -(metricVolumeFormAt g o (base p) _) = -1 * (zeroNumerator g o p X)
  rw [zeroNumerator_apply]
  ring

/-- On the actual fixed fiber, `Φ₀` is six times the ambient volume contracted
with the unit radius vector. This statement preserves its orientation sign;
it does not assume or assert the sphere-volume integral. -/
theorem zeroNumerator_fiberParametrization (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M) :
    letI : Fact (Module.finrank ℝ E = 3 + 1) := ⟨o.dimension_eq⟩
    ∀ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (X : Fin 3 → TangentSpace (𝓡 3) v),
      DifferentialForm.pullback (fiberParametrization (n := 3) g x)
        (fiberParametrization (n := 3) g x).contMDiff (zeroNumerator g o) v X =
        6 * metricVolumeFormAt g o x
          (Matrix.vecCons (vec (fiberParametrization (n := 3) g x v))
            (fun i => mvfderiv (F := TangentSpace I x) (𝓡 3)
              (fun w => vec (fiberParametrization (n := 3) g x w)) v (X i))) := by
  let : Fact (Module.finrank ℝ E = 3 + 1) := ⟨o.dimension_eq⟩
  intro v X
  change zeroNumerator g o (fiberParametrization (n := 3) g x v)
    (fun i => mfderiv (𝓡 3) SModel (fiberParametrization (n := 3) g x) v (X i)) = _
  rw [zeroNumerator_apply]
  congr 2
  apply congrArg (Matrix.vecCons (vec (fiberParametrization (n := 3) g x v)))
  funext i
  exact tautologicalCovariantDerivative_fiberParametrization g x v (X i)

end IndexTheory.AngularForm
