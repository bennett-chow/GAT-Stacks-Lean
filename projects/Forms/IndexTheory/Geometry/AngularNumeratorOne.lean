import IndexTheory.Tensor.AlternationThree
import IndexTheory.Geometry.VolumeCurvatureTensor
import IndexTheory.Tensor.ContractionAlongLinearMaps
import IndexTheory.Geometry.UnitSphereConnectionFiber
import DifferentialGeometry.Tensor.Alternating.Section
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # The second intrinsic angular numerator

The volume–curvature contraction is evaluated on the tautological section,
its actual Levi–Civita covariant derivative, and two projection derivatives.
The normalized alternation multiplied by three has the standard one-form
wedge two-form normalization.
-/

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators

noncomputable section

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

private def projectionDifferential (g : SmoothRiemannianMetric I M) :
    ContMDiffSection SModel (SFiber →L[ℝ] E) ∞
      (fun p : MetricUnitTangent g => TangentSpace SModel p →L[ℝ]
        ((projection g) *ᵖ (TangentSpace I : M → Type _)) p) := by
  refine ⟨mfderiv SModel I (projection g), ?_⟩
  have hπ := (projection g).contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  have h : ContMDiff (SModel).tangent ((SModel).prod 𝓘(ℝ, E)) ∞
      (fun z : TangentBundle SModel (MetricUnitTangent g) =>
        (⟨z.proj, mfderiv SModel I (projection g) z.proj z.2⟩ : TotalSpace E
          ((projection g) *ᵖ (TangentSpace I : M → Type _)))) := by
    intro z
    apply contMDiffAt_totalSpace.mpr
    exact ⟨contMDiffAt_proj _, (contMDiffAt_totalSpace.mp (hπ z)).2⟩
  exact h.clm_bundle_of_map

private def oneNumeratorTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    MultilinearSection ℝ SFiber SModel (TangentSpace SModel : MetricUnitTangent g → Type _) ∞ 3 :=
  MultilinearSection.contractionAlongLinearMaps (projection g) (tautologicalSection g)
    ![tautologicalCovariantDerivative g, projectionDifferential g, projectionDifferential g]
    (volumeCurvatureTensor g o)

private theorem oneNumeratorTensor_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : MetricUnitTangent g)
    (X Y Z : TangentSpace SModel p) :
    oneNumeratorTensor g o p ![X, Y, Z] =
      volumeCurvatureTensor g o (base p)
        ![vec p, tautologicalCovariantDerivative g p X,
          mfderiv SModel I (projection g) p Y, mfderiv SModel I (projection g) p Z] := by
  change volumeCurvatureTensor g o (base p) _ = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The global smooth second angular numerator `Φ₁ = εᵢⱼₖₗ uⁱ θʲ ∧ Ωₖₗ`. -/
def oneNumerator (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    DifferentialForm SModel (MetricUnitTangent g) 3 :=
  (3 : ℝ) • (oneNumeratorTensor g o).alternatization

/-- Intrinsic cyclic evaluation with the standard wedge normalization. -/
theorem oneNumerator_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : MetricUnitTangent g)
    (X Y Z : TangentSpace SModel p) :
    oneNumerator g o p ![X, Y, Z] =
      volumeCurvatureTensor g o (base p)
        ![vec p, tautologicalCovariantDerivative g p X,
          mfderiv SModel I (projection g) p Y, mfderiv SModel I (projection g) p Z] +
      volumeCurvatureTensor g o (base p)
        ![vec p, tautologicalCovariantDerivative g p Y,
          mfderiv SModel I (projection g) p Z, mfderiv SModel I (projection g) p X] +
      volumeCurvatureTensor g o (base p)
        ![vec p, tautologicalCovariantDerivative g p Z,
          mfderiv SModel I (projection g) p X, mfderiv SModel I (projection g) p Y] := by
  have hs : ∀ A B C, oneNumeratorTensor g o p ![A, C, B] =
      -oneNumeratorTensor g o p ![A, B, C] := by
    intro A B C
    rw [oneNumeratorTensor_apply, oneNumeratorTensor_apply]
    exact volumeCurvatureTensor_skew_last g o (base p) (vec p)
      (tautologicalCovariantDerivative g p A)
      (mfderiv SModel I (projection g) p B) (mfderiv SModel I (projection g) p C)
  change (3 : ℝ) * ContinuousMultilinearMap.alternatizationCLM
    (oneNumeratorTensor g o p) ![X, Y, Z] = _
  simpa only [oneNumeratorTensor_apply] using
    ContinuousMultilinearMap.three_alternatization_apply_of_skew
      (oneNumeratorTensor g o p) hs X Y Z

omit [T2Space M] in
private theorem projectionDifferential_fiberParametrization
    (g : SmoothRiemannianMetric I M) {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (x : M) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (X : TangentSpace (𝓡 n) v) :
    projectionDifferential g (fiberParametrization g x v)
      (mfderiv (𝓡 n) SModel (fiberParametrization g x) v X) = 0 := by
  have h := mfderiv_comp_apply v
    ((projection g).contMDiff.mdifferentiable (by simp) _)
    ((fiberParametrization g x).contMDiff.mdifferentiable (by simp) v) X
  have hc : (projection g) ∘ (fiberParametrization (n := n) g x) = fun _ => x := rfl
  rw [hc, mfderiv_const, zero_apply] at h
  exact h.symm

/-- The curvature numerator vanishes on the actual sphere fiber, because
both curvature inputs factor through the derivative of the fixed projection. -/
theorem oneNumerator_fiberParametrization (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M) :
    letI : Fact (Module.finrank ℝ E = 3 + 1) := ⟨o.dimension_eq⟩
    DifferentialForm.pullback (fiberParametrization (n := 3) g x)
      (fiberParametrization (n := 3) g x).contMDiff (oneNumerator g o) = 0 := by
  let : Fact (Module.finrank ℝ E = 3 + 1) := ⟨o.dimension_eq⟩
  apply ContMDiffSection.ext
  intro v
  have hz : (oneNumeratorTensor g o (fiberParametrization g x v)).compContinuousLinearMap
      (fun _ => mfderiv (𝓡 3) SModel (fiberParametrization g x) v) = 0 := by
    apply ContinuousMultilinearMap.ext
    intro X
    change volumeCurvatureTensor g o x
      (Fin.cons (vec (fiberParametrization g x v))
        (fun i => (![tautologicalCovariantDerivative g, projectionDifferential g,
          projectionDifferential g] i) (fiberParametrization g x v)
          (mfderiv (𝓡 3) SModel (fiberParametrization g x) v (X i)))) = 0
    apply ContinuousMultilinearMap.map_coord_zero _ 2
    exact projectionDifferential_fiberParametrization g x v (X 1)
  change ((3 : ℝ) • ContinuousMultilinearMap.alternatizationCLM
    (oneNumeratorTensor g o (fiberParametrization g x v))).compContinuousLinearMap
      (mfderiv (𝓡 3) SModel (fiberParametrization g x) v) = 0
  have he := ContinuousMultilinearMap.alternatizationCLM_compContinuousLinearMap
    (oneNumeratorTensor g o (fiberParametrization g x v))
    (mfderiv (𝓡 3) SModel (fiberParametrization g x) v)
  rw [hz, map_zero] at he
  apply ContinuousAlternatingMap.ext
  intro X
  change (3 : ℝ) * ((ContinuousMultilinearMap.alternatizationCLM
    (oneNumeratorTensor g o (fiberParametrization g x v))).compContinuousLinearMap
      (mfderiv (𝓡 3) SModel (fiberParametrization g x) v)) X = 0
  rw [← he]
  simp

/-- Reversing the ambient orientation reverses the actual angular numerator. -/
theorem oneNumerator_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    oneNumerator g o.opposite = -oneNumerator g o := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv]
  change oneNumerator g o.opposite p _ = (-1 : ℝ) * (oneNumerator g o p _)
  rw [oneNumerator_apply, oneNumerator_apply, volumeCurvatureTensor_opposite]
  change -_ + -_ + -_ = (-1 : ℝ) * (_ + _ + _)
  ring_nf
  rfl

end IndexTheory.AngularForm
