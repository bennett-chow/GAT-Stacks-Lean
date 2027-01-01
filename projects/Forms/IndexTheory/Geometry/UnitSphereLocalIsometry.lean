import IndexTheory.Geometry.LeviCivitaConnectorNaturality
import IndexTheory.Geometry.UnitSphereConnection

/-! # The actual unit tangent map of a local isometry -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
local notation "SE" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
local notation "SF" => 𝓘(ℝ, Fin (Module.finrank ℝ (F × F) - Module.finrank ℝ ℝ) → ℝ)

variable (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
  {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
  (hmetric : ∀ x (v w : TangentSpace I x),
    g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))

/-- The actual tangent map of a local isometry restricts to a smooth map of
actual metric unit tangent bundles. -/
def mapLocalIsometry : C^∞⟮SE, MetricUnitTangent g; SF, MetricUnitTangent h⟯ := by
  let T : MetricUnitTangent g → MetricUnitTangent h := fun p =>
    ⟨⟨f (base p), mfderiv I J f (base p) (vec p)⟩,
      (hmetric (base p) (vec p) (vec p)).symm.trans p.2⟩
  refine ⟨T, (contMDiff_iff h T).mpr ?_⟩
  exact (hf.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp (inclusion g).contMDiff

@[simp] theorem base_mapLocalIsometry (p : MetricUnitTangent g) :
    base (mapLocalIsometry g h hf hmetric p) = f (base p) := rfl

@[simp] theorem vec_mapLocalIsometry (p : MetricUnitTangent g) :
    vec (mapLocalIsometry g h hf hmetric p) = mfderiv I J f (base p) (vec p) := rfl

/-- The canonical square between the actual unit inclusions and tangent map commutes. -/
theorem inclusion_mapLocalIsometry (p : MetricUnitTangent g) :
    inclusion h (mapLocalIsometry g h hf hmetric p) = tangentMap I J f (inclusion g p) := rfl

/-- The derivative of the actual unit-bundle projection commutes with the
actual map induced by a local isometry. -/
theorem mfderiv_projection_mapLocalIsometry
    (p : MetricUnitTangent g) (X : TangentSpace SE p) :
    mfderiv I J f (base p) (mfderiv SE I (projection g) p X) =
      mfderiv SF J (projection h) (mapLocalIsometry g h hf hmetric p)
        (mfderiv SE SF (mapLocalIsometry g h hf hmetric) p X) := by
  have h₁ := mfderiv_comp_apply p (hf.contMDiff.mdifferentiable (by simp) (base p))
    ((projection g).contMDiff.mdifferentiable (by simp) p) X
  have h₂ := mfderiv_comp_apply p
    ((projection h).contMDiff.mdifferentiable (by simp) (mapLocalIsometry g h hf hmetric p))
    ((mapLocalIsometry g h hf hmetric).contMDiff.mdifferentiable (by simp) p) X
  have hc : (projection h) ∘ (mapLocalIsometry g h hf hmetric) =
      f ∘ (projection g) := rfl
  rw [hc] at h₂
  exact h₁.symm.trans h₂

variable [T2Space M] [T2Space N]

/-- Covariant differentiation of the actual tautological unit section commutes
with the actual map induced by a local isometry. -/
theorem tautologicalCovariantDerivative_mapLocalIsometry
    (p : MetricUnitTangent g) (X : TangentSpace SE p) :
    mfderiv I J f (base p) (tautologicalCovariantDerivative g p X) =
      tautologicalCovariantDerivative h (mapLocalIsometry g h hf hmetric p)
        (mfderiv SE SF (mapLocalIsometry g h hf hmetric) p X) := by
  rw [tautologicalCovariantDerivative_apply, tautologicalCovariantDerivative_apply]
  have hT : ContMDiff I.tangent J.tangent ∞ (tangentMap I J f) :=
    hf.contMDiff.contMDiff_tangentMap (by simp)
  have h₁ := mfderiv_comp_apply p
    (hT.mdifferentiable (by simp) (inclusion g p))
    ((inclusion g).contMDiff.mdifferentiable (by simp) p) X
  have h₂ := mfderiv_comp_apply p
    ((inclusion h).contMDiff.mdifferentiable (by simp) (mapLocalIsometry g h hf hmetric p))
    ((mapLocalIsometry g h hf hmetric).contMDiff.mdifferentiable (by simp) p) X
  have hc : (inclusion h) ∘ (mapLocalIsometry g h hf hmetric) =
      (tangentMap I J f) ∘ (inclusion g) := rfl
  rw [hc] at h₂
  have hnat := IndexTheory.leviCivita_connector_map_localIsometry g h hf hmetric
    (inclusion g p) (mfderiv SE I.tangent (inclusion g) p X)
  exact hnat.trans (congrArg ((LeviCivita h).connector (tangentMap I J f (inclusion g p)))
    (h₁.symm.trans h₂))

end DifferentialGeometry.MetricUnitTangent
